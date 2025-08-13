#include <iostream>
#include <vector>
#include <queue>
#include <set>
#include <algorithm>
using namespace std;

// BCube4,1 节点表示和网络拓扑
const int DIMENSION = 4; // 维度
const int LEVEL = 1;     // 层次
const int NODE_COUNT = 16; // 4^(1+1) = 16个节点

// 生成BCube4,1中节点的所有邻居
vector<int> getNeighbors(int node) {
    vector<int> neighbors;
    
    // 节点由两个分量表示: c0 和 c1
    int c0 = node % 4;//5    11
    int c1 = node / 4;//
    
    // 维度0的邻居 (同一c1组内)
    for (int i = 0; i < 4; i++) {
        if (i != c0) {//4+0（10） 4+2（12） 4+3（13）
            neighbors.push_back(c1 * 4 + i);
        }
    }
    
    // 维度1的邻居 (不同c1组)
    for (int i = 0; i < 4; i++) {
        if (i != c1) {//0+1（01）   2+1（21）  3+1（31）
            neighbors.push_back(i * 4 + c0);
        }
    }
    
    return neighbors;
}

// 使用BFS寻找从source到target的路径，避开已使用的节点
bool findPath(int source, int target, const set<int>& usedNodes, vector<int>& path) {
    vector<bool> visited(NODE_COUNT, false);
    vector<int> parent(NODE_COUNT, -1);
    queue<int> q;
    
    q.push(source);
    visited[source] = true;
    
    while (!q.empty()) {
        int current = q.front();
        q.pop();
        
        if (current == target) {
            // 构建路径
            path.clear();
            int at = target;
            while (at != -1) {
                path.push_back(at);
                at = parent[at];
            }
            reverse(path.begin(), path.end());
            return true;
        }
        
        vector<int> neighbors = getNeighbors(current);
        for (int neighbor : neighbors) {
            if (!visited[neighbor] && usedNodes.find(neighbor) == usedNodes.end()) {
                visited[neighbor] = true;
                parent[neighbor] = current;
                q.push(neighbor);
            }
        }
    }
    
    return false;
}

// 验证对于给定的s1, s2, t1, t2是否存在不相交路径
bool verifyDisjointPaths(int s1, int s2, int t1, int t2) {
    // 检查所有节点是否不同
    set<int> nodes = {s1, s2, t1, t2};
    if (nodes.size() != 4) return false;
    
    // 尝试寻找第一条路径 P1
    vector<int> path1;
    set<int> usedNodes;
    //s2和t2加入已使用集合，因为找第一个路径的时候不能用这两个点
    usedNodes.insert(s2);
    usedNodes.insert(t2);
    
    if (!findPath(s1, t1, usedNodes, path1)) {
        // 尝试交换源和目标
        if (!findPath(t1, s1, usedNodes, path1)) {
            return false;
        }
        // 如果找到了反向路径，交换源和目标以保持一致性
        swap(s1, t1);
        reverse(path1.begin(), path1.end());
    }
    
    // 将路径P1上的节点加入已使用集合
    for (int node : path1) {
        usedNodes.insert(node);
    }
    // 移除s2和t2，因为它们可以被路径P2使用
    usedNodes.erase(s2);
    usedNodes.erase(t2);
    
    // 尝试寻找第二条路径 P2
    vector<int> path2;
    if (!findPath(s2, t2, usedNodes, path2)) {
        // 尝试交换源和目标
        if (!findPath(t2, s2, usedNodes, path2)) {
            return false;
        }
        // 如果找到了反向路径，交换源和目标以保持一致性
        swap(s2, t2);
        reverse(path2.begin(), path2.end());
    }
    
    return true;
}

int main() {
    // 计数器
    uint64_t totalTests = 0;
    uint64_t passedTests = 0;
    const uint64_t CHECKPOINT = 10000; // 每1万次检查点
    
    // 遍历所有可能的四元组组合
    for (int s1 = 0; s1 < NODE_COUNT; ++s1) {
        for (int s2 = 0; s2 < NODE_COUNT; ++s2) {
            if (s2 == s1) continue;
            
            for (int t1 = 0; t1 < NODE_COUNT; ++t1) {
                if (t1 == s1 || t1 == s2) continue;
                
                for (int t2 = 0; t2 < NODE_COUNT; ++t2) {
                    if (t2 == s1 || t2 == s2 || t2 == t1) continue;
                    
                    // 验证当前四元组
                    if (verifyDisjointPaths(s1, s2, t1, t2)) {
                        ++passedTests;
                    }
                    ++totalTests;
                    
                    // 每1万次输出进度
                    if (totalTests % CHECKPOINT == 0) {
                        cout << "Progress: " << totalTests << " tests processed. " 
                             << passedTests << " passed." << endl;
                    }
                }
            }
        }
    }
    
    cout << "All tests completed!" << endl;
    cout << "Total tests: " << totalTests << endl;
    cout << "Passed tests: " << passedTests << endl;
    
    if (totalTests == passedTests) {
        cout << "Verification successful: All pairs of 2-DPC exist!" << endl;
    } else {
        cout << "Verification failed: Some pairs of 2-DPC do not exist!" << endl;
    }
    
    return 0;
}
