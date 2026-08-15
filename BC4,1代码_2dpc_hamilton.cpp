#include <iostream>
#include <fstream>
#include <vector>
#include <set>
#include <cstdint>
#include <cstring>
#include <algorithm>
using namespace std;

// ============================================================
// BCube(4,1) 的 paired 2-DPC 验证（哈密顿路径转化法）
//
// 定义(spanning paired 2-DPC):
//   给定两对不同端点 (s1,t1) 和 (s2,t2)，求两条【顶点不相交】的路径
//   P1: s1 -> t1，P2: s2 -> t2，使得 V(P1) ∪ V(P2) 覆盖【全部 16 个节点】。
//
// 转化思路:
//   在 t1 -> s2 之间加一条【单向虚拟边】，则 paired 2-DPC 等价于:
//   在 “原图 + 虚拟边(t1->s2)” 上，存在一条从 s1 到 t2、经过所有 16 个节点
//   【恰好一次】、且必须使用虚拟边(t1->s2)的哈密顿路径。走到 t1 时经过虚拟边
//   跳到 s2，正好把哈密顿路径切成 P1(s1->t1) 与 P2(s2->t2)。
//
// 求解:
//   16 个节点，用状压 DP: 状态 (mask, v, used)。
//   used: bit0 = 尚未使用虚拟边可达，bit1 = 已使用虚拟边可达。
//   转移沿 (原图邻接边) ∪ (单向虚拟边 t1->s2)。
//   最后检查 dp[FULL][t2] 是否带有“已用虚拟边”标志(bit1)。
//
// 性能:
//   dp 使用一维数组并配合“版本号”做惰性清零，避免每组四元组重复分配/清空
//   65536*16 的大数组。全量遍历 43680 组四元组可在很短时间内完成。
// ============================================================

const int NODE_COUNT = 16;      // 4^(1+1)
const int FULL = (1 << NODE_COUNT) - 1;

// 生成 BCube(4,1) 中节点的所有邻居 (原图物理邻接)
vector<int> getNeighbors(int node) {
    vector<int> neighbors;
    int c0 = node % 4;
    int c1 = node / 4;
    for (int i = 0; i < 4; i++) if (i != c0) neighbors.push_back(c1 * 4 + i); // 维度0
    for (int i = 0; i < 4; i++) if (i != c1) neighbors.push_back(i * 4 + c0); // 维度1
    return neighbors;
}

// 邻接位掩码: adjMask[v] 的第 u 位为 1 表示 v-u 原图相邻
uint32_t adjMask[NODE_COUNT];
void buildAdj() {
    for (int v = 0; v < NODE_COUNT; ++v) {
        uint32_t m = 0;
        for (int u : getNeighbors(v)) m |= (1u << u);
        adjMask[v] = m;
    }
}

// ---- 复用的全局 DP 缓冲 (一维 + 版本号惰性清零) ----
static vector<uint8_t> dpBuf;    // dp[mask*16 + v]
static vector<uint32_t> dpVer;   // 版本号，与全局 curVer 比较判断“是否本轮已写”
static uint32_t curVer = 0;

// 回溯用 (仅在需要输出路径时分配)
static vector<int> parentBuf;    // parent[(mask*16 + v)*2 + used]
static vector<uint8_t> parUsedBuf;

inline uint8_t getDp(uint32_t mask, int v) {
    size_t idx = (size_t)mask * NODE_COUNT + v;
    return (dpVer[idx] == curVer) ? dpBuf[idx] : 0;
}
inline void setDp(uint32_t mask, int v, uint8_t val) {
    size_t idx = (size_t)mask * NODE_COUNT + v;
    dpBuf[idx] = val;
    dpVer[idx] = curVer;
}

// 判断 (s1,t1,s2,t2) 是否存在 spanning paired 2-DPC。
// withPath=true 时回填两条路径到 outPath1/outPath2 (需先 ensurePathBuffers)。
bool verify2DPC(int s1, int t1, int s2, int t2, bool withPath,
                vector<int>* outPath1, vector<int>* outPath2) {
    set<int> chk = {s1, t1, s2, t2};
    if (chk.size() != 4) return false;

    ++curVer; // 开启新一轮，旧数据自动失效

    if (withPath) {
        fill(parentBuf.begin(), parentBuf.end(), -1);
        fill(parUsedBuf.begin(), parUsedBuf.end(), 0);
    }

    setDp(1u << s1, s1, 0b01); // 从 s1 出发，仅访问 s1，未用虚拟边

    for (uint32_t mask = 1; mask <= (uint32_t)FULL; ++mask) {
        for (int v = 0; v < NODE_COUNT; ++v) {
            if (!(mask & (1u << v))) continue;
            uint8_t flag = getDp(mask, v);
            if (!flag) continue;

            // (1) 原图邻接边 (不改变 used 标志)
            uint32_t c = adjMask[v];
            while (c) {
                int u = __builtin_ctz(c);
                c &= (c - 1);
                if (mask & (1u << u)) continue;
                uint32_t nmask = mask | (1u << u);
                uint8_t before = getDp(nmask, u);
                uint8_t add = flag;
                if ((before | add) != before) {
                    setDp(nmask, u, before | add);
                    if (withPath) {
                        for (int b = 0; b < 2; ++b) if (add & (1 << b)) {
                            size_t pidx = ((size_t)nmask * NODE_COUNT + u) * 2 + b;
                            parentBuf[pidx] = v;
                            parUsedBuf[pidx] = (uint8_t)b;
                        }
                    }
                }
            }

            // (2) 单向虚拟边 t1 -> s2，仅从“未用(bit0)”走一次，走后置“已用(bit1)”
            if (v == t1 && (flag & 0b01)) {
                int vu = s2;
                if (!(mask & (1u << vu))) {
                    uint32_t nmask = mask | (1u << vu);
                    uint8_t add = 0b10;
                    uint8_t before = getDp(nmask, vu);
                    if ((before | add) != before) {
                        setDp(nmask, vu, before | add);
                        if (withPath) {
                            size_t pidx = ((size_t)nmask * NODE_COUNT + vu) * 2 + 1;
                            parentBuf[pidx] = v;
                            parUsedBuf[pidx] = 0; // 来时“未用”
                        }
                    }
                }
            }
        }
    }

    // 终点 t2，访问全部节点，且必须已用虚拟边(bit1)
    if (!(getDp(FULL, t2) & 0b10)) return false;
    if (!withPath) return true;

    // ---- 回溯还原哈密顿路径，再按虚拟边切成 P1、P2 ----
    vector<int> ham;
    int mask = FULL, v = t2, used = 1;
    while (v != -1) {
        ham.push_back(v);
        size_t pidx = ((size_t)mask * NODE_COUNT + v) * 2 + used;
        int pv = parentBuf[pidx];
        int pUsed = parUsedBuf[pidx];
        mask &= ~(1u << v);
        v = pv;
        used = pUsed;
    }
    reverse(ham.begin(), ham.end());

    outPath1->clear();
    outPath2->clear();
    int cut = -1;
    for (int i = 0; i + 1 < (int)ham.size(); ++i)
        if (ham[i] == t1 && ham[i + 1] == s2) { cut = i; break; }
    if (cut == -1) return true;
    outPath1->assign(ham.begin(), ham.begin() + cut + 1); // s1..t1
    outPath2->assign(ham.begin() + cut + 1, ham.end());   // s2..t2
    return true;
}

int main(int argc, char** argv) {
    buildAdj();

    // 分配复用缓冲
    dpBuf.assign((size_t)(1 << NODE_COUNT) * NODE_COUNT, 0);
    dpVer.assign((size_t)(1 << NODE_COUNT) * NODE_COUNT, 0);
    parentBuf.assign((size_t)(1 << NODE_COUNT) * NODE_COUNT * 2, -1);
    parUsedBuf.assign((size_t)(1 << NODE_COUNT) * NODE_COUNT * 2, 0);

    // 输出文件路径 (可通过命令行参数覆盖)
    string outFile = (argc > 1) ? argv[1] : "BC4,1_2dpc_result.txt";
    ofstream fout(outFile);
    if (!fout) {
        cerr << "无法打开输出文件: " << outFile << endl;
        return 1;
    }

    uint64_t totalTests = 0, passedTests = 0;
    vector<vector<int>> failedCases; // 记录不存在 2-DPC 的四元组

    fout << "===== BCube(4,1) spanning paired 2-DPC 验证 =====" << endl;
    fout << "方法: 加单向虚拟边(t1->s2)，等价求 s1->t2 的哈密顿路径 (状压DP)" << endl;
    fout << "定义: 存在顶点不相交的 P1(s1->t1)、P2(s2->t2)，且并集覆盖全部 16 节点" << endl;
    fout << "-------------------------------------------------" << endl;

    for (int s1 = 0; s1 < NODE_COUNT; ++s1)
    for (int t1 = 0; t1 < NODE_COUNT; ++t1) {
        if (t1 == s1) continue;
        for (int s2 = 0; s2 < NODE_COUNT; ++s2) {
            if (s2 == s1 || s2 == t1) continue;
            for (int t2 = 0; t2 < NODE_COUNT; ++t2) {
                if (t2 == s1 || t2 == t1 || t2 == s2) continue;
                bool ok = verify2DPC(s1, t1, s2, t2, false, nullptr, nullptr);
                if (ok) ++passedTests;
                else failedCases.push_back({s1, t1, s2, t2});
                ++totalTests;
            }
        }
    }

    fout << "Total tests : " << totalTests << endl;
    fout << "Passed tests: " << passedTests << endl;
    fout << "Failed tests: " << (totalTests - passedTests) << endl;
    fout << "-------------------------------------------------" << endl;

    if (failedCases.empty()) {
        fout << "结论: 验证成功 —— BCube(4,1) 对所有端点对都存在 spanning 2-DPC!" << endl;
    } else {
        fout << "结论: 验证失败 —— 以下 " << failedCases.size()
             << " 组端点不存在 spanning 2-DPC (s1,t1,s2,t2):" << endl;
        int cnt = 0;
        for (auto& f : failedCases) {
            fout << "  (" << f[0] << "," << f[1] << "," << f[2] << "," << f[3] << ")";
            if (++cnt % 6 == 0) fout << endl;
        }
        if (cnt % 6) fout << endl;
    }

    // 附: 给出前几组通过用例的具体路径, 便于人工核对
    fout << "-------------------------------------------------" << endl;
    fout << "样例路径 (前若干组通过用例, 用于核对覆盖全部 16 节点):" << endl;
    int shown = 0;
    for (int s1 = 0; s1 < NODE_COUNT && shown < 5; ++s1)
    for (int t1 = 0; t1 < NODE_COUNT && shown < 5; ++t1) {
        if (t1 == s1) continue;
        for (int s2 = 0; s2 < NODE_COUNT && shown < 5; ++s2) {
            if (s2 == s1 || s2 == t1) continue;
            for (int t2 = 0; t2 < NODE_COUNT && shown < 5; ++t2) {
                if (t2 == s1 || t2 == t1 || t2 == s2) continue;
                vector<int> p1, p2;
                if (verify2DPC(s1, t1, s2, t2, true, &p1, &p2)) {
                    fout << "  端点(s1=" << s1 << ",t1=" << t1
                         << ",s2=" << s2 << ",t2=" << t2 << "):" << endl;
                    fout << "    P1(len=" << p1.size() << "):";
                    for (int x : p1) fout << " " << x;
                    fout << endl;
                    fout << "    P2(len=" << p2.size() << "):";
                    for (int x : p2) fout << " " << x;
                    fout << "   [P1+P2=" << (p1.size() + p2.size()) << " 节点]" << endl;
                    ++shown;
                }
            }
        }
    }

    fout.close();

    // 控制台简要提示
    cout << "验证完成。Total=" << totalTests
         << " Passed=" << passedTests
         << " Failed=" << (totalTests - passedTests) << endl;
    cout << "详细结果已写入: " << outFile << endl;
    return 0;
}
