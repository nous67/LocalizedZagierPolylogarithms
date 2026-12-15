"""Regression checks on the dependency trace, independent of the source line counts."""
from pathlib import Path
import sys

root=Path(__file__).resolve().parent
path=Path(sys.argv[1]) if len(sys.argv)>1 else root/'result-dependencies.tsv'
data={tag:set() for tag in ['Zagier','Goncharov','Joint','Paired','Regulator','Depth','Aligned','Decomposition','Skew','Full']}
for line in path.read_text().splitlines():
    tag,mod,key=line.split('\t',2)
    if key in data[tag]:
        raise ValueError(f'duplicate declaration {tag} {key}')
    data[tag].add(key)

edge='GoncharovCut.Presentation.Spec.EdgeRealization'
diagram='BBDR.Published.Diagram'
vol='BBDR.Published.IntegralBorel'
pr='NumberFieldReview.LocalPeriods'
direct='ProductCount.uniform'
separate={'PairedDensity.compare_at','PairedDensity.reference_limit','PairedDensity.normalized_count','PairedCount.marginals'}
def check(tag,required,forbidden):
    names=data[tag]
    missing=required-names
    extra=forbidden&names
    if missing or extra:
        raise RuntimeError((tag,sorted(missing),sorted(extra)))
    print(f'{tag} passed | {len(names):,} project constants | {len(required)} required and {len(forbidden)} excluded names')
check('Zagier',{direct,vol,diagram,'BBDR.Published.integral_zagier_all_weights'},separate|{edge,pr})
check('Goncharov',{direct,edge,edge+'.shrinking_window'},separate|{diagram,vol})
check('Joint',{direct,vol,diagram,edge,pr,'NumberFieldReview.from_sources'},
    separate|{edge+'.BorelProportional'})
check('Paired',separate|{'PairedDensity.kappa'}, {edge,diagram,vol,pr})
r={'BBDR.Published.source_zagier','BBDR.Published.diagram_unique',vol,diagram,direct}
d={edge,pr,direct,'NumberFieldAudit.goncharov','NumberFieldReview.cmrr44_integrals','NumberFieldReview.cmrr42_integrals','NumberFieldReview.cmrr44_graded','SourceCut.transport_distinct','NumberFieldAudit.map_weight'}
a=r|d|{'NumberFieldAudit.aligned','GoncharovCut.Presentation.SourceAffine.toFull_word'}
g={'SourceSpanning.distinct_span','SourceRatios.generic','NumberFieldAudit.from_decomposition'}
check('Regulator',r,separate|{edge,pr})
check('Depth',d,separate|{diagram,vol,'BBDR.Published.ComparisonExists'})
check('Aligned',a,separate|g)
check('Decomposition',a|g,separate)
check('Skew',r|{'BBDR.Published.zagier_of_skew','BBDR.Published.comparison_of_skew','BBDR.from_skew','BBDR.Published.comparison_primitive_iff'},separate|{edge,pr})
check('Full',a|g|{'NumberFieldAudit.full_results', 'NumberFieldAudit.one_whole', 'NumberFieldAudit.fullLi_one', 'NumberFieldAudit.one_span', 'NumberFieldAudit.higher_span_iff', 'NumberFieldAudit.assemble_graded', 'NumberFieldAudit.full_classical', 'NumberFieldAudit.FullClassicalSpan', 'NumberFieldAudit.fullWeight', 'NumberFieldAudit.AssembledGraded'},separate|{'BBDR.Published.skewComparison'})
print('This tests named dependencies of compiled terms. It cannot identify definitions with external mathematics.')

