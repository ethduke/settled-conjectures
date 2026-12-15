"""Export and check graph6 and CSV data using the kernel-checked row table."""
from check_count import graphs, V, maps, ROOT
from itertools import combinations
import csv

def graph6(r):
    bits = [r[i] >> j & 1 for j in V for i in range(j)]
    return chr(63+16) + ''.join(chr(63 + sum(bits[a+i] << (5-i) for i in range(6)))
                               for a in range(0,120,6))

def export(folder):
    with (folder / 'wang16.g6').open('w') as out, (folder / 'wang16.csv').open('w', newline='') as table:
        wr=csv.writer(table,lineterminator='\n')
        wr.writerow(['index','complementing_permutations']+[f'row{i}' for i in V])
        for n,r in enumerate(graphs):
            print(graph6(r),file=out)
            complement = tuple(65535 ^ v ^ (1 << i) for i,v in enumerate(r))
            wr.writerow([n,sum(1 for _ in maps(r,complement)),*r])

if __name__=='__main__':
    export(ROOT)
