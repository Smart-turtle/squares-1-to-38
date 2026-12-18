from pathlib import Path
import json, sys, re, hashlib
from itertools import combinations
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

from reportlab import __file__ as rlpath
from pypdf import PdfReader

here=Path(__file__).resolve().parent
base=here.parent
def read(path):return path.read_text(encoding="utf-8-sig")
def layout(n):
    rows=[tuple(map(int,k.split())) for k in read(base/f'example{n}.txt').splitlines()]
    assert [s for s,x,y in rows]==[s for s in range(1,39) if n==139 or s!=6]
    for s,x,y in rows:
        assert 0<=x<=n-s and 0<=y<=n-s
    for (s,x,y),(t,a,b) in combinations(rows,2):
        assert x+s<=a or a+t<=x or y+s<=b or b+t<=y
    return {s:(x,y) for s,x,y in rows}

def draw():
    # Vector artwork. VeraBd ships with ReportLab.
    pdfmetrics.registerFont(TTFont("Label",str(Path(rlpath).parent/"fonts"/"VeraBd.ttf")))
    ink='#132F42'
    c=Canvas(str(here/'packing.pdf'),pagesize=(328,328),invariant=True,initialFontName="Label")
    c.setAuthor('')
    c.setCreator('ReportLab')
    c.setTitle('An axis-parallel packing in a square of side 139')
    c.setSubject('One square of each integer side from 1 to 38')
    u=326/139
    c.translate(1,1)
    c.setLineWidth(.5)
    for s,(x,y) in layout(139).items():
        fill='#D6E4ED' if s>=31 else '#B7DCD7' if s>=20 else '#6EB6B3' if s>=10 else '#F6C891'
        c.setFillColor(HexColor(fill))
        c.setStrokeColor(HexColor(ink))
        c.rect(x*u,y*u,s*u,s*u,fill=1,stroke=1)
        if s>=4:
            size=min(12,s*u*.53)
            c.setFont('Label',size)
            c.setFillColor(HexColor(ink))
            c.drawCentredString((x+s/2)*u,(y+s/2)*u-.346*size,str(s))
    c.setStrokeColor(HexColor(ink))
    c.setLineWidth(1.25)
    c.rect(0,0,326,326,fill=0,stroke=1)
    c.showPage()
    c.save()
    assert len(PdfReader(str(here/'packing.pdf')).pages)==1

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    draw()
