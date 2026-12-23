"""Twelve small programs: a description, inputs, and a reference that gives the wanted output."""
import csv,io,heapq,collections,base64,re
T={}
def task(name,spec,*inputs):
    def d(f): T[name]=(spec,[(i,f(i)) for i in inputs]); return f
    return d
@task('words','Read text from standard input. A word is a maximal run of ASCII letters; compare words without regard to case. Print the 5 most frequent words, one per line, as `COUNT WORD` with the word in lower case, ordered by count from high to low and then alphabetically. Print fewer lines if there are fewer words.',
 'The cat and the dog. The bird, and THE fish; a cat!\n','one\n','','b a c B A c d e f g\nz-z z9z\n')
def _(s):
    c=collections.Counter(re.findall('[a-z]+',s.lower())); return ''.join(f'{n} {w}\n' for w,n in sorted(c.items(),key=lambda x:(-x[1],x[0]))[:5])
@task('csv','Standard input is a CSV file whose first line is a header. Fields may be in double quotes; inside quotes, commas are ordinary characters and `""` stands for one quote. No field holds a line break. For each data row print its fields joined with ` | `. Then print `total: X`, where X is the sum of the column whose header is `amount`, with exactly 2 decimals.',
 'name,amount\nbolt,1.50\n"nut, large",2.25\n','amount,note\n10,"say ""hi"""\n-3.5,\n0.13,x\n','id,amount\n')
def _(s):
    r=list(csv.reader(io.StringIO(s))); k=r[0].index('amount'); return ''.join(' | '.join(x)+'\n' for x in r[1:])+f'total: {sum(float(x[k]) for x in r[1:]):.2f}\n'
@task('ini','Standard input is an INI file. Lines are trimmed of spaces. Blank lines and lines starting with `;` or `#` are skipped. `[name]` starts a section. `key = value` sets a key (spaces around key and value are trimmed; split at the first `=`); a later value for the same key of the same section replaces the earlier one. Keys before any section have the section name `global`. Any other line is an error. Print every setting as `section.key=value`, sorted by that whole text before the `=`. If there are errors, print nothing but `error on line N` for the first one (lines count from 1).',
 '[b]\nx = 1\n; note\n[a]\ny=2=3\nx =  hello world \n','k=v\n\n[s]\nk = 1\nk = 2\n','[s]\nok = 1\nbroken\nalso broken\n','# only a comment\n')
def _(s):
    sec='global'; d={}
    for i,l in enumerate(s.split('\n'),1):
        l=l.strip()
        if not l or l[0] in ';#': continue
        if l[0]=='[' and l[-1]==']': sec=l[1:-1]
        elif '=' in l: k,v=l.split('=',1); d[sec+'.'+k.strip()]=v.strip()
        else: return f'error on line {i}\n'
    return ''.join(f'{k}={d[k]}\n' for k in sorted(d))
@task('hexdump','Read all bytes of standard input and print them 16 per line: the offset as 8 lower-case hex digits, two spaces, each byte as 2 lower-case hex digits separated by one space, padded with spaces to the width of a full line (47 characters), two spaces, then the bytes as characters between `|` and `|`, where bytes outside 32..126 show as `.`. End with a line that holds only the total number of bytes as 8 lower-case hex digits.',
 'Hello, world! This is a test.\n','','0123456789abcdef','tab\there \u00e9\n')
def _(s):
    b=s.encode(); o=''
    for i in range(0,len(b),16):
        c=b[i:i+16]; o+=f'{i:08x}  {c.hex(" "):<47}  |{"".join(chr(x) if 32<=x<=126 else "." for x in c)}|\n'
    return o+f'{len(b):08x}\n'
@task('rpn','Each line of standard input is an expression in reverse Polish notation with tokens separated by spaces: decimal numbers (which may be negative) and the operators + - * /. For each line print the result with exactly 3 decimals, or `error: stack` when an operator lacks operands or anything but one value is left at the end, `error: divide` when dividing by zero, or `error: token TOKEN` for an unknown token. The first error met from left to right is the one to print. Skip blank lines.',
 '3 4 + 2 *\n1 2\n+\n4 0 /\n2 x +\n','-1.5 2 *\n\n10 4 /\n5\n','1 2 + + q\n8 2 3 - /\n')
def _(s):
    o=''
    for l in s.split('\n'):
        if not l.split(): continue
        st=[]; e=None
        for t in l.split():
            if t in '+-*/' and len(t)==1:
                if len(st)<2: e='error: stack'; break
                b=st.pop(); a=st.pop()
                if t=='/' and b==0: e='error: divide'; break
                st.append(a+b if t=='+' else a-b if t=='-' else a*b if t=='*' else a/b)
            else:
                try: st.append(float(t))
                except ValueError: e=f'error: token {t}'; break
        if e is None and len(st)!=1: e='error: stack'
        o+=(e or f'{st[0]:.3f}')+'\n'
    return o
@task('lru','Simulate a least-recently-used cache of strings. The first line of standard input is its capacity (at least 1). Every other line is a command: `put KEY VALUE` stores a value (and makes the key most recent), dropping the least recently used key first if a new key does not fit; `get KEY` prints the value, or `miss`, and makes the key most recent; `del KEY` removes a key if present; `list` prints the keys from most to least recent, separated by spaces (an empty line if there are none).',
 '2\nput a 1\nput b 2\nget a\nput c 3\nget b\nlist\n','1\nlist\nput x 1\nput x 2\nget x\ndel x\nget x\ndel y\nlist\n','3\nput a 1\nput b 2\nput c 3\nput a 9\nput d 4\nlist\nget b\nget a\nlist\n')
def _(s):
    L=s.strip().split('\n'); n=int(L[0]); d=collections.OrderedDict(); o=''
    for l in L[1:]:
        p=l.split()
        if p[0]=='put':
            if p[1] not in d and len(d)>=n: d.popitem(last=False)
            d[p[1]]=p[2]; d.move_to_end(p[1])
        elif p[0]=='get':
            if p[1] in d: d.move_to_end(p[1]); o+=d[p[1]]+'\n'
            else: o+='miss\n'
        elif p[0]=='del': d.pop(p[1],None)
        else: o+=' '.join(reversed(d))+'\n'
    return o
@task('routes','Standard input describes roads: each line `road A B LENGTH` is a two-way road between two named towns with a whole-number length, and each line `route A B` asks for the shortest route using all the roads in the whole input, including later ones. For each `route` line in order, print `LENGTH: A > X > B`, or `none` when there is no route or a town is unknown. A route from a known town to itself is `0: A`. The tests never have two shortest routes of equal length.',
 'road a b 5\nroad b c 2\nroad a c 9\nroute a c\nroute c a\nroute a a\n','route x y\nroad x z 1\nroute x y\nroad z y 4\nroad q r 1\nroute x q\n','road n1 n2 7\nroad n1 n3 9\nroad n1 n6 14\nroad n2 n3 10\nroad n2 n4 15\nroad n3 n4 11\nroad n3 n6 2\nroad n4 n5 6\nroad n5 n6 9\nroute n1 n5\nroute n2 n6\n')
def _(s):
    g=collections.defaultdict(list); q=[]
    for l in s.split('\n'):
        p=l.split()
        if p and p[0]=='road': g[p[1]].append((p[2],int(p[3]))); g[p[2]].append((p[1],int(p[3])))
        elif p: q.append(p[1:])
    o=''
    for a,b in q:
        h=[(0,[a])] if a in g and b in g else []; seen=set(); r='none'
        while h:
            d,p=heapq.heappop(h)
            if p[-1]==b: r=f'{d}: '+' > '.join(p); break
            if p[-1] in seen: continue
            seen.add(p[-1])
            for n,w in g[p[-1]]: heapq.heappush(h,(d+w,p+[n]))
        o+=r+'\n'
    return o
@task('wrap','The first line of standard input is a width W. The rest is text in paragraphs separated by one or more blank lines. Reflow each paragraph: its words, separated by single spaces, fill each line as far as possible without going over W characters (Unicode code points, not bytes); a word longer than W gets a line of its own. Then pad every line but the last of each paragraph to exactly W by widening the gaps between words, with the extra spaces given one at a time to the gaps from the left; a line with one word is not padded. Print the paragraphs with one empty line between them.',
 '16\nThis is an example of text\njustification.\n','10\ncaf\u00e9 na\u00efve \u00fcber cool\n\n\nextraordinarily long word here\n','5\na b c d e f\n')
def _(s):
    w,_,t=s.partition('\n'); w=int(w); out=[]
    for p in re.split(r'\n\s*\n',t.strip('\n')):
        L=[]; c=[]
        for x in p.split():
            if c and len(' '.join(c+[x]))>w: L.append(c); c=[]
            c.append(x)
        L.append(c); r=[]
        for l in L[:-1]:
            if len(l)>1:
                sp=w-sum(map(len,l)); q,m=divmod(sp,len(l)-1); r.append(''.join(x+' '*(q+(i<m)) for i,x in enumerate(l[:-1]))+l[-1])
            else: r.append(l[0])
        out.append('\n'.join(r+[' '.join(L[-1])]))
    return '\n\n'.join(out)+'\n'
@task('runs','Each line of standard input is `enc TEXT` or `dec TEXT`, where TEXT is everything after the first space and is never empty. `enc` replaces each run of the same character (Unicode code point) with its length and the character, always writing the length, also for 1. `dec` does the reverse, where a count has one or more digits; if TEXT is not a valid encoding (no count, a count of 0, or a count with no character after it) print `invalid`. The text to encode never holds digits. Print one line for each line of input.',
 'enc aaabcc\ndec 3a1b2c\nenc \u00e9\u00e9\u00e9 \u4e2d\n','dec 12x\ndec ab\ndec 0a\ndec 3\ndec 2\u00e91 1!\n')
def _(s):
    o=''
    for l in s.split('\n'):
        if not l: continue
        k,t=l.split(' ',1)
        if k=='enc': o+=''.join(f'{len(m[0])}{m[1]}' for m in re.finditer(r'(.)\1*',t))+'\n'
        else:
            m=re.fullmatch(r'(?:([0-9]+)[^0-9])+',t); p=re.findall(r'([0-9]+)([^0-9])',t)
            o+=(''.join(int(n)*c for n,c in p) if m and all(int(n) for n,_ in p) else 'invalid')+'\n'
    return o
@task('build_order','Each line of standard input is `target: dep dep ...` (the list may be empty). A dependency without a line of its own is a target without dependencies. Print all targets, one per line, in an order where each comes after its dependencies; whenever several could come next, take the alphabetically smallest. If there is a cycle, print only `cycle: ` followed by the names of all targets that could not be ordered, sorted and separated by spaces.',
 'app: lib util\nlib: util\nutil:\n','c:\nb: a\nd: b c\n','a: b\nb: a\nc: a\nd:\n')
def _(s):
    d={}
    for l in s.split('\n'):
        if l: k,_,r=l.partition(':'); d.setdefault(k,set()).update(r.split()); [d.setdefault(x,set()) for x in r.split()]
    done=[]
    while True:
        r=sorted(k for k in d if k not in done and d[k]<=set(done))
        if not r: break
        done.append(r[0])
    left=sorted(set(d)-set(done))
    return 'cycle: '+' '.join(left)+'\n' if left else ''.join(x+'\n' for x in done)
@task('calc','Each line of standard input is an assignment `name = expression` or an expression. Expressions have whole numbers (64-bit signed), names, + - * / with the usual precedence, unary minus and parentheses; / truncates toward zero. Spaces between tokens do not matter. For an expression print its value; an assignment prints nothing. For a line with a problem print `line N: ` and `syntax`, `unknown NAME` or `divide by zero` (lines count from 1), and go on; such a line assigns nothing. No line has more than one problem. Skip blank lines but count them.',
 'x = 3 + 4 * 2\nx\n(x - 1) / -4\ny\n','2 * (3 + 4\n\n10 / (5 - 5)\n-7 / 2\na=5\na = b\na*a - -a\n','1 +\n--3\n2*3-4*5\n')
def _(s):
    v={}; o=''
    for n,l in enumerate(s.split('\n'),1):
        if not l.strip(): continue
        m=re.match(r'\s*([A-Za-z_]\w*)\s*=(.*)',l); e=m[2] if m else l; t=re.findall(r'\d+|[A-Za-z_]\w*|\S',e); i=0
        def at():
            nonlocal i
            if i>=len(t): raise SyntaxError
            c=t[i]; i+=1
            if c=='-': return -at()
            if c=='(':
                r=su()
                if i>=len(t) or t[i]!=')': raise SyntaxError
                i+=1; return r
            if c.isdigit(): return int(c)
            if c[0].isalpha() or c[0]=='_': 
                if c not in v: raise KeyError(c)
                return v[c]
            raise SyntaxError
        def mu():
            nonlocal i
            r=at()
            while i<len(t) and t[i] in '*/':
                c=t[i]; i+=1; b=at()
                if c=='*': r*=b
                else:
                    if b==0: raise ZeroDivisionError
                    q=abs(r)//abs(b); r=q if (r<0)==(b<0) else -q
            return r
        def su():
            nonlocal i
            r=mu()
            while i<len(t) and t[i] in '+-':
                c=t[i]; i+=1; b=mu(); r=r+b if c=='+' else r-b
            return r
        try:
            r=su()
            if i<len(t): raise SyntaxError
            if m: v[m[1]]=r
            else: o+=f'{r}\n'
        except SyntaxError: o+=f'line {n}: syntax\n'
        except KeyError as k: o+=f'line {n}: unknown {k.args[0]}\n'
        except ZeroDivisionError: o+=f'line {n}: divide by zero\n'
    return o
@task('meetings','Each line of standard input is `HH:MM-HH:MM NAME`: a booking on one day in 24-hour time, where the end is later than the start and NAME is the rest of the line. Merge bookings that overlap or touch. Print each merged block, by start time, as `HH:MM-HH:MM (N min): NAMES`, where N is its length in minutes and NAMES are the different names in it, sorted by bytes and separated by `, `. Then print `free: ` and the length in minutes of the longest gap between two neighbouring blocks, or 0. If any line has an invalid time (hour over 23, minute over 59, or not two digits each) or an end that is not after its start, print only `bad line N` for the first such line, counting from 1.',
 '09:00-10:00 standup\n09:30-11:00 design review\n13:00-13:30 lunch\n','10:00-11:00 b\n08:00-08:30 a\n11:00-12:15 b\n','09:00-10:00 a\n24:00-25:00 b\n','10:00-09:00 x\n')
def _(s):
    r=[]
    for n,l in enumerate(s.strip('\n').split('\n'),1):
        m=re.fullmatch(r'([01]\d|2[0-3]):([0-5]\d)-([01]\d|2[0-3]):([0-5]\d) (.*)',l)
        if not m or int(m[3])*60+int(m[4])<=int(m[1])*60+int(m[2]): return f'bad line {n}\n'
        r.append((int(m[1])*60+int(m[2]),int(m[3])*60+int(m[4]),m[5]))
    b=[]
    for a,z,n in sorted(r):
        if b and a<=b[-1][1]: b[-1][1]=max(z,b[-1][1]); b[-1][2].add(n)
        else: b.append([a,z,{n}])
    f=lambda t:f'{t//60:02}:{t%60:02}'
    return ''.join(f'{f(a)}-{f(z)} ({z-a} min): {", ".join(sorted(n))}\n' for a,z,n in b)+f'free: {max([y[0]-x[1] for x,y in zip(b,b[1:])]+[0])}\n'
if __name__=='__main__':
    for k,(s,c) in T.items(): print('##',k); [print(repr(o)) for i,o in c]
