"""Cross-check the solver by directly counting packed cells on small boards."""
from solve import maximum

def scores(n, r, diagonal=False):
    crosses = [sum(1 << ((i+di)*r+j+dj) for di in (-1,0,1) for dj in (-1,0,1)
                   if diagonal or not di*dj)
               for i in range(1,n-1) for j in range(1,r-1)]
    result = [0]*(n*r+1)
    for board in range(1 << (n*r)):
        m = board.bit_count()
        result[m] = max(result[m], sum(board & a == a for a in crosses))
    return result

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    total = 0
    for n in range(1,6):
        for r in range(1,6):
            if n*r <= 16:
                assert scores(n,r) == [maximum(n,r,m) for m in range(n*r+1)]
                total += 1 << (n*r)
    assert scores(3,3)[5] == 1 and scores(3,3,True)[5] == 0
    assert scores(3,3,True)[9] == 1
    a = 2**4096+1
    for m in (0, 5, a, 3*a-4, 3*a):
        assert maximum(3,a,m) == maximum(a,3,m) == min(a-2,max(0,(m-2)//3))
    print(total, 'boards checked, diagonal control separated, large strips passed')
