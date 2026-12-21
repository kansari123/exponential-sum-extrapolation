"""Regenerate the chart in this directory with python3 examples/plot.py."""
from pathlib import Path
from math import sqrt
from extrapolation import two_waves

def x(t):
    return 66 + 460*t

def y(v):
    return 280 - 60*v

ink, muted = '#182a3a', '#526474'
svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 930 436" width="930" height="436" role="img" aria-labelledby="title desc">',
       '<title id="title">Three sums of two waves with the same observed energy</title>',
       '<desc id="desc">The curves have root mean square one from time zero to one. At time 1.5, gaps of 4, 2 and 0.1 give magnitudes of 1.552, 3.029 and 3.604. The sharp upper bound is the square root of 13.</desc>',
       '<rect width="930" height="436" fill="white"/>',
       '<rect x="66" y="48" width="460" height="348" fill="#edf5fa"/>',
       '<g font-family="Arial, Helvetica, sans-serif" font-size="16">']

def label(left, top, value, color=ink, anchor='middle', size=16):
    svg.append(f'<text x="{left}" y="{top}" font-size="{size}" text-anchor="{anchor}" fill="{color}">{value}</text>')

def line(x1,y1,x2,y2,color):
    svg.append(f'<path d="M{x1} {y1} L{x2} {y2}" stroke="{color}" fill="none"/>')

label(296,30,'Observed interval',ink,size=18)
label(641,30,'Extrapolation',ink,size=18)
for v in (-1,0,1,2,3):
    line(66,y(v),756,y(v),'#8c9aa6' if v == 0 else '#d9e1e7')
    label(48,y(v)+6,str(v),muted,'end')
for t in (0,0.5,1,1.5):
    line(x(t),48,x(t),396,'#778b9c' if t==1 else '#d9e1e7')
    label(x(t),420,f'{t:g} s',muted)
for gap,color in [(4,'#9c4c1c'),(2,'#11735d'),(0.1,'#1849a0')]:
    points=' '.join(f'{x(j/400):.2f},{y(two_waves(j/400,gap,0.5)):.2f}' for j in range(601))
    svg.append(f'<polyline fill="none" stroke="{color}" stroke-width="3.4" points="{points}"/>')
    v=two_waves(1.5,gap,0.5)
    svg.append(f'<circle cx="756" cy="{y(v)}" r="4.5" fill="{color}"/>')
    label(770,y(v)+5,f'{v:.3f}   (h = {gap:g})',color,'start',16)
label(770,30,'Limit  √13',ink,'start',18)
svg.append('</g></svg>')
Path(__file__).with_name('two-waves.svg').write_text('\n'.join(svg)+'\n')
