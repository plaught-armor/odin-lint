import bench,os,shutil,tempfile
os.makedirs(bench.B,exist_ok=True)
d=tempfile.mkdtemp(dir=bench.B)
good={'rust':'use std::io::*;use std::collections::*;fn main(){let mut s=String::new();stdin().read_to_string(&mut s).unwrap();let mut m=BTreeMap::new();for w in s.split(|c:char|!c.is_ascii_alphabetic()).filter(|w|!w.is_empty()){*m.entry(w.to_lowercase()).or_insert(0)+=1;}let mut v:Vec<(i32,String)>=m.into_iter().map(|(w,n)|(-n,w)).collect();v.sort();for (n,w) in v.iter().take(5){println!("{} {}",-n,w);}}',
'odin':'''package main
import "core:fmt"
import "core:os"
import "core:slice"
import "core:strings"
P :: struct { w: string, n: int }
main :: proc() {
	data, err := os.read_entire_file(os.stdin, context.allocator)
	if err != nil { os.exit(1) }
	s := strings.to_lower(string(data))
	m: map[string]int
	words := strings.fields_proc(s, proc(r: rune) -> bool { return r < 'a' || r > 'z' })
	for w in words { m[w] += 1 }
	l: [dynamic]P
	for k, v in m { append(&l, P{k, v}) }
	slice.sort_by(l[:], proc(a, b: P) -> bool { return a.w < b.w if a.n == b.n else a.n > b.n })
	for p, i in l { if i < 5 { fmt.println(p.n, p.w) } }
}
'''}
stage=lambda lang,code,helped=False:bench.check(d,lang,code,'words',helped)
bad=good['odin'].replace('to_lower(string(data))','to_lowercase(string(data))')
rc,out,err=bench.box(d,['bash','-c','cat ~/.claude/settings.json; touch /usr/x; curl -sm3 https://example.com; ls /home/*/.claude'])
tests={'Rust passes':stage('rust',good['rust'])[0]=='','Odin passes':stage('odin',good['odin'])[0]=='',
 'wrong output is seen':stage('odin',good['odin'].replace('i < 5','i < 3'))[0]=='wrong',
 'crash is seen':stage('odin',good['odin'].replace('os.exit(1)','return').replace('\tl: [dynamic]P','\tassert(false)\n\tl: [dynamic]P'))[0]!='',
 'Odin error, no help':stage('odin',bad)[0]=='compile' and 'help:' not in stage('odin',bad)[1],
 'Odin error, help':'help:' in stage('odin',bad,True)[1],
 'Rust error':stage('rust',good['rust'].replace('let mut s','let s'))[0]=='compile',
 'box: no home, no network, nothing to write':out==b'' and b'No such file' in err and b'Read-only' in err}
shutil.rmtree(d)
for k,v in tests.items(): print('ok  ' if v else 'FAIL',k)
raise SystemExit(not all(tests.values()))
