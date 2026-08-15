#include <iostream>
#include <fstream>
#include <vector>
#include <set>
#include <array>
#include <cstdint>
#include <algorithm>
#include <chrono>
using namespace std;

// ============================================================
// BCube(4,1) 的 spanning paired 2-DPC 验证 (DFS + 强剪枝)
// (与 BCube(5,1) 版本同一套算法, 仅维度 N 不同)
//
// 定义(spanning paired 2-DPC):
//   给定两对不同端点 (s1,t1)、(s2,t2)，求两条【顶点不相交】的路径
//   P1: s1->t1, P2: s2->t2，使 V(P1)∪V(P2) 覆盖【全部 16 个节点】。
//
// 转化:
//   加【单向虚拟边】t1->s2，等价于求 s1->t2、经过所有 16 个节点、
//   且必须使用虚拟边(t1->s2) 的哈密顿路径。走到 t1 时经虚拟边跳到 s2，
//   正好把哈密顿路径切成 P1(s1->t1) 与 P2(s2->t2)。
//
// 方法:
//   DFS + 连通性洪泛剪枝 + 度数剪枝 + 两个结构强剪枝(A/B) + Warnsdorff 排序。
//   相比状压 DP, 该方法内存极小、单组通常仅数十个搜索节点。
// ============================================================

const int N = 4;                 // 维度大小
const int NODE_COUNT = N * N;     // 16
uint32_t adjMask[NODE_COUNT];     // 原图邻接位掩码

vector<int> getNeighbors(int node) {
    vector<int> nb;
    int c0 = node % N;
    int c1 = node / N;
    for (int i = 0; i < N; i++) if (i != c0) nb.push_back(c1 * N + i); // 维度0: 同 c1 组
    for (int i = 0; i < N; i++) if (i != c1) nb.push_back(i * N + c0); // 维度1: 同 c0 组
    return nb;
}

void buildAdj() {
    for (int v = 0; v < NODE_COUNT; ++v) {
        uint32_t m = 0;
        for (int u : getNeighbors(v)) m |= (1u << u);
        adjMask[v] = m;
    }
}

// ---- DFS 全局状态 ----
static int g_t1, g_s2, g_t2;
static uint32_t g_full;

// 连通性剪枝: 从 cur 出发经(原图边 ∪ 剩余可用虚拟边)洪泛, 检查能否覆盖所有未访问节点。
static bool connectivityOK(int cur, uint32_t remaining, bool virtUsable) {
    if (remaining == 0) return true;
    uint32_t reached = 0;
    uint32_t frontier = 0;
    auto pushEdges = [&](int v, bool vUse) {
        uint32_t e = adjMask[v] & remaining;
        // 虚拟边 t1->s2 (单向)
        if (vUse && v == g_t1 && (remaining & (1u << g_s2))) e |= (1u << g_s2);
        frontier |= (e & ~reached);
    };
    pushEdges(cur, virtUsable);
    while (frontier) {
        int u = __builtin_ctz(frontier);
        uint32_t ub = (1u << u);
        frontier &= ~ub;
        if (reached & ub) continue;
        reached |= ub;
        pushEdges(u, virtUsable);
    }
    return reached == remaining;
}

// DFS 寻找哈密顿路径(必用虚拟边、终点 t2、覆盖全部节点)。
static bool dfs(int cur, uint32_t visitedMask, int count, bool virtUsed,
                vector<int>& path) {
    if (count == NODE_COUNT) {
        return (cur == g_t2) && virtUsed; // 必须停在 t2 且用过虚拟边
    }
    if (cur == g_t2) return false;        // t2 只能是终点

    uint32_t remaining = g_full & ~visitedMask;

    // 连通性剪枝
    if (!connectivityOK(cur, remaining, !virtUsed)) return false;

    // 度数剪枝: 除 t2 外未访问点在剩余图至少需 2 个连接(进/出); t2 只需 1。
    // s2 只能由虚拟边进入, 故单独拆成 “入口(靠 t1) + 出口” 检查。
    {
        uint32_t r = remaining;
        while (r) {
            int w = __builtin_ctz(r);
            r &= (r - 1);
            if (!virtUsed && w == g_s2) {
                bool inOK = (remaining & (1u << g_t1)) || (cur == g_t1);
                if (!inOK) return false;
                uint32_t out = adjMask[w] & (remaining & ~(1u << w));
                int need = (w == g_t2) ? 0 : 1;
                if ((int)__builtin_popcount(out) < need) return false;
                continue;
            }
            uint32_t nb = adjMask[w] & (remaining | (1u << cur));
            int deg = __builtin_popcount(nb);
            int need = (w == g_t2) ? 1 : 2;
            if (deg < need) return false;
        }
    }

    // 强剪枝(A): 到达 t1 时唯一后继必须是虚拟边 -> s2
    if (!virtUsed && cur == g_t1) {
        if (remaining & (1u << g_s2)) {
            path.push_back(g_s2);
            if (dfs(g_s2, visitedMask | (1u << g_s2), count + 1, true, path)) return true;
            path.pop_back();
        }
        return false;
    }

    // 强剪枝(B): s2 只能由虚拟边进入 => 普通扩展禁止走到 s2
    uint32_t cand = adjMask[cur] & remaining;
    if (!virtUsed) cand &= ~(1u << g_s2);

    // Warnsdorff: 优先走剩余度数小的邻居
    array<int, NODE_COUNT> order{};
    int m = 0;
    uint32_t c = cand;
    while (c) { int u = __builtin_ctz(c); c &= (c - 1); order[m++] = u; }

    auto degIn = [&](int u) {
        // adjMask[u] 第 u 位恒为 0, 无需再排除 u
        return __builtin_popcount(adjMask[u] & remaining);
    };
    sort(order.begin(), order.begin() + m, [&](int a, int b) {
        return degIn(a) < degIn(b);
    });

    for (int i = 0; i < m; ++i) {
        int u = order[i];
        path.push_back(u);
        if (dfs(u, visitedMask | (1u << u), count + 1, virtUsed, path)) return true;
        path.pop_back();
    }
    return false;
}

// 验证一组端点; 若传出参数则回填 P1,P2
bool verify2DPC(int s1, int t1, int s2, int t2,
                vector<int>* outP1 = nullptr, vector<int>* outP2 = nullptr) {
    set<int> chk = {s1, t1, s2, t2};
    if (chk.size() != 4) return false;

    g_t1 = t1; g_s2 = s2; g_t2 = t2;
    g_full = (NODE_COUNT == 32) ? 0xFFFFFFFFu : ((1u << NODE_COUNT) - 1);

    vector<int> path;
    path.reserve(NODE_COUNT);
    path.push_back(s1);
    bool ok = dfs(s1, (1u << s1), 1, false, path);
    if (!ok) return false;
    if (!outP1 && !outP2) return true;

    // 找虚拟边切分点 (t1 紧跟 s2)
    int cut = -1;
    for (int i = 0; i + 1 < (int)path.size(); ++i)
        if (path[i] == t1 && path[i + 1] == s2) { cut = i; break; }
    if (cut == -1) return true;
    if (outP1) outP1->assign(path.begin(), path.begin() + cut + 1);
    if (outP2) outP2->assign(path.begin() + cut + 1, path.end());
    return true;
}

int main(int argc, char** argv) {
    buildAdj();

    string outFile = (argc > 1) ? argv[1] : "BC4,1_2dpc_result.txt";
    ofstream fout(outFile);
    if (!fout) { cerr << "无法打开输出文件: " << outFile << endl; return 1; }

    fout << "===== BCube(4,1) spanning paired 2-DPC 验证 (DFS+强剪枝) =====" << endl;
    fout << "方法: 加单向虚拟边(t1->s2)，等价求 s1->t2 的哈密顿路径 (DFS+连通性/度数剪枝)" << endl;
    fout << "定义: 存在顶点不相交的 P1(s1->t1)、P2(s2->t2)，且并集覆盖全部 16 节点" << endl;
    fout << "-------------------------------------------------" << endl;
    fout.flush();

    uint64_t totalTests = 0, passedTests = 0;
    vector<array<int,4>> failedCases;
    auto tStart = chrono::steady_clock::now();

    for (int s1 = 0; s1 < NODE_COUNT; ++s1)
    for (int t1 = 0; t1 < NODE_COUNT; ++t1) {
        if (t1 == s1) continue;
        for (int s2 = 0; s2 < NODE_COUNT; ++s2) {
            if (s2 == s1 || s2 == t1) continue;
            for (int t2 = 0; t2 < NODE_COUNT; ++t2) {
                if (t2 == s1 || t2 == t1 || t2 == s2) continue;
                bool ok = verify2DPC(s1, t1, s2, t2);
                if (ok) ++passedTests;
                else failedCases.push_back({s1, t1, s2, t2});
                ++totalTests;
            }
        }
    }

    auto tEnd = chrono::steady_clock::now();
    double total_sec = chrono::duration<double>(tEnd - tStart).count();

    fout << "Total tests : " << totalTests << endl;
    fout << "Passed tests: " << passedTests << endl;
    fout << "Failed tests: " << (totalTests - passedTests) << endl;
    fout << "总用时: " << total_sec << " s" << endl;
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

    // 样例路径
    fout << "-------------------------------------------------" << endl;
    fout << "样例路径 (前若干组通过用例, 核对覆盖全部 16 节点):" << endl;
    int shown = 0;
    for (int s1 = 0; s1 < NODE_COUNT && shown < 5; ++s1)
    for (int t1 = 0; t1 < NODE_COUNT && shown < 5; ++t1) {
        if (t1 == s1) continue;
        for (int s2 = 0; s2 < NODE_COUNT && shown < 5; ++s2) {
            if (s2 == s1 || s2 == t1) continue;
            for (int t2 = 0; t2 < NODE_COUNT && shown < 5; ++t2) {
                if (t2 == s1 || t2 == t1 || t2 == s2) continue;
                vector<int> p1, p2;
                if (verify2DPC(s1, t1, s2, t2, &p1, &p2)) {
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
    cout << "验证完成。Total=" << totalTests << " Passed=" << passedTests
         << " Failed=" << (totalTests - passedTests)
         << "  用时 " << total_sec << "s" << endl;
    cout << "详细结果已写入: " << outFile << endl;
    return 0;
}
