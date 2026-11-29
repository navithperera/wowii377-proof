import sys
import itertools, ast, networkx as nx
def brute(n,par):
    G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from((v,par[v-1]) for v in range(1,n))
    assert nx.is_tree(G)
    deg=dict(G.degree()); D=max(deg.values()); M={v for v in G if deg[v]==D}
    I=sum(1 for v in M if not any(u in M for u in G[v]))
    s=sorted(deg.values()); m=s[n//2]
    gt=min(k for k in range(1,n+1) for S in itertools.combinations(range(n),k) if all(any(u in S for u in G[v]) for v in G))
    return I,m,gt
bad=0; cnt=0; tight=0
for line in open(sys.argv[1]):
    a,rest=line.split(' ',1); n=int(a)
    lst=ast.literal_eval(rest[:rest.index(']')+1]); I,m,gt=map(int,rest[rest.index(']')+1:].split())
    b=brute(n,lst); cnt+=1
    if b!=(I,m,gt): bad+=1; print("MISMATCH",n,lst,(I,m,gt),b)
    if I+m==gt: tight+=1
    assert I+m<=gt
print("checked",cnt,"labelled trees; mismatches",bad,"; equality cases",tight)
