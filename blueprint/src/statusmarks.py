r"""
Local plasTeX package for this blueprint. It adds to `blueprint`:

* the look of `axiom` nodes in the dependency graph (inputs that are assumed),
* `\leftout`, for statements of the article that are not formalized,
* a legend that says what the colors mean here.

A result is dark green if Lean proves it from its standard axioms alone, and light green if it also
depends on one of the assumed axioms. The plugin computes this from the graph: a node is "fully
proved" when all its ancestors are proved, and an axiom has no proof.
"""
from jinja2 import Template
from plasTeX import Command
from plastexdepgraph.Packages.depgraph import item_kind
from leanblueprint.Packages.blueprint import CHECKMARK_TPL

AXIOM_BORDER, AXIOM_FILL = '#B3261E', '#F6B8B0'
LEFTOUT_BORDER, LEFTOUT_FILL = '#8A8A8A', '#E3E3E3'


class leftout(Command):
    r"""\leftout"""
    str = ''  # prints nothing

    def digest(self, tokens):
        Command.digest(self, tokens)
        self.parentNode.userdata['leftout'] = True


# Shown beside the heading of each item. An axiom gets no check mark.
STATUS_TPL = Template("""
    {% if obj.thmName == 'axiom' %}
    <span class="status assumed">assumed, not proved</span>
    {% elif obj.userdata.leftout %}
    <span class="status">not formalized</span>
    {% elif obj.userdata.leanok and ('proved_by' not in obj.userdata or obj.userdata.proved_by.userdata.leanok) %}
    <span title="formalized">✓</span>
    {% endif %}
""")


def ProcessOptions(options, document):
    graph_data = document.userdata['dep_graph']
    extras = document.userdata['thm_header_extras_tpl']
    extras[:] = [STATUS_TPL if t is CHECKMARK_TPL else t for t in extras]
    base_color, base_fill = graph_data['colorizer'], graph_data['fillcolorizer']

    def colorizer(node):
        if item_kind(node) == 'axiom':
            return AXIOM_BORDER
        if node.userdata.get('leftout'):
            return LEFTOUT_BORDER
        return base_color(node)

    def fillcolorizer(node):
        if item_kind(node) == 'axiom':
            return AXIOM_FILL
        if node.userdata.get('leftout'):
            return LEFTOUT_FILL
        return base_fill(node)

    graph_data['colorizer'] = colorizer
    graph_data['fillcolorizer'] = fillcolorizer
    graph_data['shapes'] = {'definition': 'box', 'axiom': 'hexagon'}

    def make_legend():
        graph_data['legend'] = [
            ('Boxes', 'definitions'),
            ('Ellipses', 'theorems and lemmas'),
            ('Red hexagons', 'the three inputs that are <em>assumed</em>, as Lean axioms'),
            ('Dark green', 'proved in Lean from its standard axioms alone'),
            ('Light green ellipses', 'proved in Lean, using at least one of the three assumed inputs'),
            ('Grey', 'in the article, not formalized'),
            ('Dashed arrows', 'used in the statement'),
            ('Solid arrows', 'used in the proof'),
        ]

    # After the callback of the blueprint package (150), which fills the default legend.
    document.addPostParseCallbacks(160, make_legend)
