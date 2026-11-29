def hs(n):
    # h1,h2,h3 : Z/n -> {-1,0,1}, pointwise a permutation, each summing to 0
    H=[(-1,0,1),(0,1,-1),(1,-1,0)]
    k=(n-3)//2
    for _ in range(k): H+= [(-1,0,1),(1,0,-1)]
    return H
def build(n):
    m=(n-1)//2
    f=lambda d: d-m; g=lambda s: s-m
    H=hs(n)
    P=[[None]*n for _ in range(n)]
    def val(c,a,b):
        d=(a+b)%n; s=(a+2*b)%n
        return 3*(n*f(d)+g(s))+H[d][c]
    A={}
    C=0
    for i in range(n):
        for j in range(n):
            for k in range(n):
                A[i,j,k]=C+(val(0,j,k) if i==0 else 0)+(val(1,i,k) if j==0 else 0)+(val(2,i,j) if k==0 else 0)
    sums=[]
    for a in range(n):
        for b in range(n):
            sums.append(sum(A[i,a,b] for i in range(n)))
            sums.append(sum(A[a,j,b] for j in range(n)))
            sums.append(sum(A[a,b,k] for k in range(n)))
    sums.sort()
    return sums==list(range(sums[0],sums[0]+3*n*n))
print([ (n,build(n)) for n in range(3,26,2)])
