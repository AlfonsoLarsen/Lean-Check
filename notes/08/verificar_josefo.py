"""Controles finitos de Josefo. Ejecutar con Python 3.10 o posterior y sin -O."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb

def calcular(p, N):
    J=[0,0]
    saltos=[]
    for n in range(2,N+1):
        x=J[-1]+p
        J.append(x%n)
        if n>=p and x>=n:
            assert 0<=J[n]<=p-2
            saltos.append(n)
        if n>=p:
            assert J[n]-J[n-1]==p-n*int(x>=n)
    assert saltos
    for u in saltos:
        v=u+(u-J[u]+p-2)//(p-1)
        assert abs((p-1)*v-p*u)<=p-2
    por_saltos=[saltos[0]]
    j=J[saltos[0]]
    while True:
        u=por_saltos[-1]
        v=u+(u-j+p-2)//(p-1)
        if v>N:
            break
        j=j+p*(v-u)-v
        assert j==J[v]
        por_saltos.append(v)
    assert por_saltos==saltos
    return J,saltos

def test_valor(p,B,J,U,N):
    # (1-z) sum_{n=1}^N J(n) z^n, incluido borde derecho.
    z=Q(1,B)
    f=sum(J[n]*z**n for n in range(1,N+1))
    pref=p*z+sum((p+J[n-1]-J[n])*z**n for n in range(2,p))
    g=p*z*(1-z**N)/(1-z)-pref-sum(n*z**n for n in U if n<=N)
    assert (1-z)*f==g-J[N]*z**(N+1)
    # Comprueba el operador de Euler hasta orden 3, coeficiente a coeficiente.
    for s in range(4):
        M=lambda j:sum(n**j*J[n]*z**n for n in range(1,N+1))
        izq=M(s)-z*sum(comb(s,j)*M(j) for j in range(s+1))
        der=p*sum(n**s*z**n for n in range(1,N+1))-p*z
        der-=sum((p+J[n-1]-J[n])*n**s*z**n for n in range(2,p))
        der-=sum(n**(s+1)*z**n for n in U if n<=N)
        der-=J[N]*(N+1)**s*z**(N+1)
        assert izq==der
    # J(n)<n y cola exacta de sum n z^n.
    err=z**(N+1)*((N+1)-N*z)/(1-z)**2
    k=10**20
    assert int(k*f)==int(k*(f+err))
    return str(int(k*f)//k)+'.'+str(int(k*f)%k).zfill(20)

def marcas(p):
    # Pesos r^j (j=-4,...,6) tras limpiar denominadores.
    w=[p**j*(p-1)**(10-j) for j in range(11)]
    nr=0
    for d in range(1,5):
        C={sum(m):0 for m in combinations(w,d)}
        assert len(C)==comb(len(w),d)
        for l in range(d+1):
            for m in combinations_with_replacement(w,l):
                s=sum(m)
                if s in C:C[s]+=1
        assert set(C.values())=={1}
        nr+=len(C)
    return nr

if __name__=='__main__':
    tot=0
    for p in range(2,21):
        J,U=calcular(p,50000)
        tot+=marcas(p)
        for B in [2,3,10]:
            v=test_valor(p,B,J,U,160)
            if p in [2,3,4,5] and B==2:
                print('paso',p,'U',U[:10],'J(1/2)',v)
    print('Pasos 2 a 20 hasta n=50000. OK')
    print('Bases 2,3,10. Prefijos y operador de Euler a órdenes 0,1,2,3. OK')
    print(tot,'marcas verificadas en once posiciones, grados 1 a 4. OK')


def orbita_y_denominadores():
    for p in range(2,21):
        N=50000
        J,U=calcular(p,N)
        x=1
        gaps=[]
        for n in range(1,N+1):
            while x<=(p-1)*n:
                d=(x+p-2)//(p-1)
                assert d==n
                gaps.append(d)
                x+=d
            assert x==p*n-J[n]
        assert [d for d in gaps if d>=p]==U
    x=1
    for h in range(1,601):
        if x%2: q=h
        x=(3*x+1)//2
        assert Q(x*2**h,3**h).denominator==3**q
    print("Órbita por umbrales y diferencias, pasos 2 a 20. OK")
    print("Denominador reducido en el paso 3 para 1 <= h <= 600. OK")

def simultaneo():
    from bisect import bisect_left
    U=calcular(3,50000)[1]
    V=calcular(4,50000)[1]
    # Conservamos las dos etiquetas cuando coincide el valor.
    W=[0]+U+V
    s=sorted(x+y for x,y in combinations_with_replacement(W,2))
    expected=[(27372,28581,473),(34769,35431,327),(41620,42589,331),(48992,49961,444)]
    print("a b f anterior siguiente brecha")
    for a in (6069,20482):
        for b in (21776,29035):
            assert a in U and b in V
            f=a+b
            i=bisect_left(s,f)
            assert s[i-1]<f==s[i]<s[i+1]<50000
            row=s[i-1],s[i+1],min(f-s[i-1],s[i+1]-f)
            assert row==expected.pop(0)
            print(a,b,f,*row)
    assert not expected

if __name__=='__main__':
    orbita_y_denominadores()
    simultaneo()

