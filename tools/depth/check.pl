my ($l,$f,$r,$o)=@ARGV; my (%f,%n,%run,%c,%fn);
open F,$f; while(<F>){chomp; my @c=split /\t/,$_,-1; $f{$c[1]}=[@c[2..5]]}
open R,$r; while(<R>){ /^M (\w+) Original \{ equal: (\d+), different: (None|Some\("([^"]*))/ or next; $run{$1}= defined $4 ? "differs: $4" : $2 ? "equal $2" : "undecided" }
open L,$l; my $h=<L>; my @r=map{chomp;[split /\t/]}<L>; $n{$_->[0]}++ for @r;
open O,">$o"; print O "entry\tis_target\tsite\tpushed\tsites_in_function\tverdict\tmissing_bytes\tproof\toriginal_run\n";
for(@r){ my ($e,$t,$s,$p)=@$_; my $x=$f{$e}; my ($v,$m,$why)=("unproven","","");
 if(!$x){$why="not in results.tsv"}
 elsif($x->[3]=~/pops/){ my %m; $m{$2-$1}=1 while $x->[3]=~/at (-?\d+), saved at (-?\d+)/g; my @m=sort{$a<=>$b}keys %m; $m=join"/",@m; $why=$x->[3]; $v=(grep{$_<=0||$_>400}@m)?"unproven":"confirmed"; $m="" if $v eq "unproven" }
 elsif($x->[3]){ my %m; $m{abs($1-$2)}=1 while $x->[3]=~/joins (-?\d+)\/(-?\d+)/g; $m=join"/",sort{$a<=>$b}keys %m; $v="likely"; $why="paths meet at different depths: $x->[3]" }
 elsif($x->[0] eq "open"){$why="walk incomplete"} elsif($x->[2]){$why="a leave without a pop before it"} elsif(!$x->[1]){$why="no saved register to check"}
 else{$v="cleared";$why="$x->[1] pops from their own slot"}
 $fn{$v}{$t}{$e}=1; $c{$v}{$t}++; $q{$v}{$n{$e}==1?($m eq $p?"single site, missing = pushed":"single site, other"):"several sites"}++; print O join("\t",$e,$t,$s,$p,$n{$e},$v,$m,$why,$run{$e}//"not run"),"\n" }
for my $v(sort keys %c){ for my $t(sort keys %{$c{$v}}){ print "$v target=$t sites $c{$v}{$t} functions ".keys(%{$fn{$v}{$t}})."\n" } print "   $_ $q{$v}{$_}\n" for sort keys %{$q{$v}} }
