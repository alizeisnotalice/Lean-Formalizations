"""Search for short lists of atoms. Only angles.py decides validity.
Uses NumPy and scipy.optimize.linprog. Precomputed atoms are supplied.
"""
from angles import D, F, SPECTRA, LIMIT, vertex, point, local, coverage, Path, json
import sys
import numpy as np
from scipy.optimize import linprog

def solve_spectrum(name):
    spec = np.array(list(map(int,name)))
    def powers(ts):
        return np.exp(1j*ts[:,None]*spec[None,:])
    grid = 2*np.pi*np.arange(96)/96
    phases = np.exp((2j*np.pi/12)*np.arange(12))
    angles = np.repeat(grid[::4],len(phases))
    weights = np.tile(phases,24)
    aux = powers(grid)
    records = {}
    def search(key,threshold):
        if key in records:
            if records[key][0]<=threshold or records[key][2]:
                return records[key][0]
        s,t,v = key
        goal = np.array([complex(*z) for z in point(name,s,t,v)])
        ts,ws = angles,weights
        it = 0
        while True:
            rows = powers(ts)*ws[:,None]
            fit = linprog(np.ones(len(rows)), A_eq=np.c_[rows.real,rows.imag].T,
                          b_eq=np.r_[goal.real,goal.imag], method='highs-ds')
            if not fit.success:
                raise RuntimeError(fit.message)
            dual = fit.eqlin.marginals
            c = dual[:4]-1j*dual[4:]
            ht = np.abs(aux@c)
            tops, = np.where((ht>=np.roll(ht,1))&(ht>=np.roll(ht,-1)))
            z = grid[tops]
            for _ in range(4):
                e = powers(z)
                p,dp,ddp = e@c,e@(1j*spec*c),e@(-spec**2*c)
                d1 = np.real(np.conj(p)*dp)
                d2 = np.real(np.conj(p)*ddp)+np.abs(dp)**2
                z = z - np.clip(d1/np.where(d2<0,d2,-1),-.035,.035)
            heights = powers(z)@c
            gap = np.max(abs(heights))-1
            if fit.fun < float(threshold)-1.e-5 or it>=17 or gap<1.e-6 or fit.fun/(1+max(gap,0))>float(threshold)+.0001:
                atoms = []
                for j in np.nonzero(fit.x>0)[0]:
                    e = np.exp(1j*ts[j])*(D-2)
                    value = fit.x[j]*ws[j]*D
                    atoms.append([round(float(k)) for k in (e.real,e.imag,value.real,value.imag)])
                upper = vertex(name,s,t,v,atoms)
                if upper <= threshold or gap < 1.e-6 or it>=17 or fit.fun/(1+max(gap,0))>float(threshold)+.0001:
                    if key not in records or upper<records[key][0]:
                        records[key] = (upper,atoms,gap<1.e-6 or it>=17)
                    return records[key][0]
            ts = np.r_[ts,z]
            ws = np.r_[ws,np.conj(heights)/abs(heights)]
            it+=1
    used=set()
    def box(s,a,b,k):
        h = F(1,2**k)
        if local(name,s,a,a+h,b,b+h):
            return
        corners = [(s,u,v) for u in (a,a+h) for v in (b,b+h)]
        threshold = LIMIT[name]-F(71,100)*h*h
        if k>=1 and all(search(key,threshold)<=threshold for key in corners):
            used.update(corners)
            return
        if k>=10:
            print('failure',name,s,a,b,k,[(key,records.get(key,(0,))[0]) for key in corners])
            raise RuntimeError("more accuracy needed")
        for u in (a,a+h/2):
            for v in (b,b+h/2):
                box(s,u,v,k+1)
    for s in (1,-1):
        for b in (-1,0):
            box(s,F(0),F(b),0)
    out=[]
    for key in sorted(used):
        s,a,b = key
        d = max(a.denominator,b.denominator)
        out.append([s,int(d*a),int(d*b),d.bit_length()-1,records[key][1]])
    coverage(name,out)
    return out

if __name__ == '__main__':
    path = Path(__file__).with_name('vertices.json')
    data = json.loads(path.read_text()) if path.exists() else {}
    for name in (sys.argv[1:] or SPECTRA):
        data[name] = solve_spectrum(name)
        path.write_text('{\n'+',\n'.join(json.dumps(k)+':[\n'+',\n'.join(json.dumps(v,separators=(',',':')) for v in rows)+'\n]' for k,rows in data.items())+'\n}\n')
