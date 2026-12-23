
const $=id=>document.getElementById(id);

const alternate={"graph": {"kernel": {"branch": "project", "row": 1, "column": 1, "span": 2, "needs": [], "anchor": "tex-eq:kernel", "title": "Jacobi theta kernel", "section": "§1 · Equation (1.1)", "detail": "Differentiate the Jacobi theta expression to define the even kernel K."}, "quotient": {"branch": "project", "row": 2, "column": 1, "span": 2, "needs": ["kernel"], "anchor": "tex-sec:quotient", "title": "Translation quotient", "section": "§2 · The translation quotient", "detail": "Identify the closed span of translates and determine the root spaces of the quotient generator."}, "inverse": {"branch": "project", "row": 3, "column": 1, "span": 2, "needs": ["quotient"], "anchor": "tex-eq:v", "title": "Convolution and inverse square", "section": "§1 · Convolution kernel v", "detail": "Convolution defines the trace-class operator A on the even quotient."}, "excess": {"branch": "upstream", "row": 3, "column": 3, "span": 1, "needs": [], "anchor": "proof-prime-excess", "title": "Forward prime excess", "section": "§5 · Prime excess", "detail": "A violation of the critical-line statement gives frequent excess for any chosen rational prime in one number field."}, "digit": {"branch": "upstream", "row": 3, "column": 4, "span": 1, "needs": [], "anchor": "proof-digit-primes", "title": "Digit primes", "section": "§5 · Digit primes", "detail": "Choose a digit prime in the same field, with prime norm above the threshold for the lower bound."}, "upper": {"branch": "upstream", "row": 3, "column": 5, "span": 1, "needs": [], "anchor": "proof-upper-estimate", "title": "Arithmetic upper bound", "section": "§5 · Upper estimate", "detail": "Fix prices and bound the gain of every admissible example eventually on the excess scales."}, "lower": {"branch": "upstream", "row": 3, "column": 6, "span": 1, "needs": [], "anchor": "proof-lower-estimate", "title": "Gain lower bound", "section": "§5 · Lower estimate", "detail": "For those prices, choose a size parameter and construct examples with arbitrarily large gain eventually."}, "powers": {"branch": "project", "row": 4, "column": 1, "span": 1, "needs": ["inverse"], "anchor": "tex-prop:powers", "title": "Positive power limit", "section": "§3 · Normalized powers", "detail": "The normalized absolute powers converge in trace norm and retain the algebraic count at each positive modulus."}, "product": {"branch": "project", "row": 4, "column": 2, "span": 1, "needs": ["inverse"], "anchor": "tex-eq:unpaired", "title": "Paired Ξ product", "section": "§2 · Determinant of A", "detail": "The determinant of the original inverse square records the complex parameters and their orders."}, "radii": {"branch": "project", "row": 5, "column": 1, "span": 1, "needs": ["powers"], "anchor": "tex-thm:radii", "title": "Self-adjoint signed operator", "section": "§1 · Signed radii theorem", "detail": "The two signed copies give a self-adjoint operator with compact resolvent and the full count at each radius."}, "finite": {"branch": "project", "row": 5, "column": 2, "span": 1, "needs": ["powers"], "anchor": "tex-sec:finite", "title": "Finite arithmetic matrices", "section": "§4 · Finite arithmetic matrices", "detail": "Truncated Euler products and finite sections recover the same positive limit in the prescribed order."}, "weil": {"branch": "project", "row": 5, "column": 3, "span": 1, "needs": [], "anchor": "tex-prop:weil", "title": "Weil explicit formula", "section": "§5 · Explicit-formula proposition", "detail": "The explicit formula identifies the parameter sum with the prime, gamma and pole terms."}, "reality": {"branch": "assembly", "row": 5, "column": 4, "span": 2, "needs": ["excess", "digit", "upper", "lower"], "anchor": "tex-prop:reality", "title": "Spectral reality", "section": "§5 · Reality by comparison", "detail": "Use the same field, scale filter, prices and size parameter in the two bounds, then specialize the resulting critical-line statement."}, "identification": {"branch": "assembly", "row": 6, "column": 2, "span": 4, "needs": ["radii", "product", "weil", "reality"], "anchor": "tex-sec:identification", "title": "Hilbert–Pólya identification", "section": "§5 · Identifying the signed spectrum", "detail": "Combine reality with the signed-radius construction to identify the spectrum, multiplicities, determinant and trace."}, "spectrum": {"branch": "assembly", "row": 7, "column": 2, "span": 1, "needs": ["identification"], "anchor": "proof-spectrum", "title": "Full spectrum", "section": "§5 · Identification proof, spectrum", "detail": "Each opposite pair of real parameters coincides with the signed radii supplied by the construction."}, "multiplicities": {"branch": "assembly", "row": 7, "column": 3, "span": 1, "needs": ["identification"], "anchor": "proof-multiplicities", "title": "Exact multiplicities", "section": "§5 · Identification proof, eigenspace dimensions", "detail": "Each eigenspace dimension equals the analytic order of the corresponding zero."}, "determinant": {"branch": "assembly", "row": 7, "column": 4, "span": 1, "needs": ["identification"], "anchor": "proof-determinant", "title": "Fredholm determinant", "section": "§5 · Identification proof, determinant", "detail": "The products for A and B agree, giving the normalized Fredholm determinant on one even copy."}, "trace": {"branch": "assembly", "row": 7, "column": 5, "span": 1, "needs": ["identification"], "anchor": "proof-hilbert-trace", "title": "Explicit-formula trace", "section": "§5 · Identification proof, trace", "detail": "The spectral trace on both signed copies equals the full Weil functional on the stated test class."}}, "links": {"Manuscript": "paper/hilbert-polya-short-proof.html", "Technical proof": "paper/hilbert-polya-technical-proof.html", "Kernel audit": "audit/kernel-summary.json", "Dependency data": "audit/completed-proof.json"}};

(() => {
  const graph = alternate.graph;
  const references = {
    kernel: {"technical": [["v2-kernel", "§1.1 · Kernel and transform"]], "lean": [["Spectral/OperatorKernel.lean", "K", 80], ["Spectral/OperatorEntire.lean", "integral_K_eq_Xi", 58]]},
    quotient: {"technical": [["v2-orbit", "§1.2 · Translation quotient"], ["v2-resolvent", "§1.3 · Resolvent and derivative chains"]], "lean": [["Spectral/OperatorOrbit.lean", "orbit_iff_jets", 10], ["Spectral/OperatorArithmeticMultiplicity.lean", "root_order", 15]]},
    inverse: {"technical": [["v2-inverse-square", "§1.4 · Reflection and inverse square"]], "lean": [["Spectral/OperatorKernelInv.lean", "A", 400]]},
    excess: {"technical": [["v2-regular-scales", "§2.1 · Regular scales and prime excess"], ["v2-prime-inputs", "§2.51 · Prime inputs"]], "lean": [["OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Theorem.lean", "primeTarget", 123]]},
    digit: {"technical": [["v2-digit-primes", "§2.2 · Digit primes"], ["v2-prime-inputs", "§2.51 · Prime inputs"]], "lean": [["OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Exists.lean", "hasDigitPrimes", 128]]},
    upper: {"technical": [["v2-pressure-bound", "§2.4 · Tensor product upper bound"], ["v2-exact-extraction", "§2.18 · Exact extraction"]], "lean": [["OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Theorem.lean", "arithmeticBound", 109]]},
    lower: {"technical": [["v2-digit-construction", "§2.5 · Independent digits"], ["v2-digit-assembly", "§2.35 · Unbounded gain"]], "lean": [["OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/UnboundedGain.lean", "gainLowerBound", 32]]},
    powers: {"technical": [["v2-powers", "§1.5 · Recovering dimension"], ["v2-power-tails", "§1.6 · Trace tails"]], "lean": [["Spectral/OperatorPowerConvergence.lean", "norm_limit", 14], ["Spectral/OperatorPowerConvergence.lean", "joint_trace", 28]]},
    product: {"technical": [["v2-inverse-square", "§1.4 · Reflection and inverse square"], ["map-determinant", "Ch. 3 · Fredholm determinant"]], "lean": [["Spectral/XiPairedProduct.lean", "xi_paired_hasProd", 54], ["Spectral/OperatorPrimalFredholm.lean", "primal_fredholm_xi", 112]]},
    radii: {"technical": [["v2-signed-domain", "§1.7 · Signed operator and domain"], ["v2-powers", "§1.5 · Recovering dimension"]], "lean": [["Spectral/OperatorSignedDomain.lean", "signed_selfAdjoint", 33], ["Spectral/OperatorLimitMultiplicity.lean", "eigenspace_count", 72]]},
    finite: {"technical": [["v2-euler", "§1.8 · Finite Euler approximation"]], "lean": [["Spectral/OperatorPowerLimits.lean", "first_power", 65], ["Spectral/OperatorPowerLimits.lean", "second_power", 70], ["Spectral/OperatorQuotientLimit.lean", "quotient_outer_limit", 78]]},
    weil: {"technical": [["map-weil", "Ch. 3 · Weil contour calculation"], ["map-trace", "Ch. 3 · Hilbert space trace"]], "lean": [["Spectral/CompactWeil.lean", "compact_weil", 51], ["Spectral/CompactCentral.lean", "explicit_formula_of_contour", 924]]},
    reality: {"technical": [["v2-common-gain", "§2.3 · The common gain"], ["v2-identification", "Ch. 3 · Arithmetic comparison"]], "lean": [["OpenAIComparisonIdentification.lean", "critical_line_of_inputs", 17], ["OpenAIComparisonIdentification.lean", "reality_of_inputs", 30]]},
    identification: {"technical": [["v2-identification", "Ch. 3 · Arithmetic comparison"], ["map-dimensions", "Ch. 3 · Spectrum and dimensions"]], "lean": [["OpenAIComparisonIdentification.lean", "identification_of_inputs", 37], ["OpenAIComparisonConcrete.lean", "identification_from_upstream_comparison", 20]]},
    spectrum: {"technical": [["map-dimensions", "Ch. 3 · Spectrum and dimensions"]], "lean": [["Spectral/OperatorRealSpectrum.lean", "spectrum_eq", 18]]},
    multiplicities: {"technical": [["map-dimensions", "Ch. 3 · Spectrum and dimensions"], ["v2-powers", "§1.5 · Recovering dimension"]], "lean": [["Spectral/OperatorRealSpectrum.lean", "multiplicity", 25], ["Spectral/OperatorLimitMultiplicity.lean", "eigenspace_count", 72]]},
    determinant: {"technical": [["map-determinant", "Ch. 3 · Fredholm determinant"]], "lean": [["Spectral/OperatorRealDeterminant.lean", "determinant", 59]]},
    trace: {"technical": [["map-trace", "Ch. 3 · Hilbert space trace"], ["map-weil", "Ch. 3 · Weil contour calculation"]], "lean": [["Spectral/OperatorRealTrace.lean", "trace", 48]]}
  };
  for (const result of document.querySelectorAll('[data-result]')) {
    const key = result.dataset.result;
    const refs = references[key];
    const [file,decl,line] = refs.lean[0];
    const base = window.proofRepository ? window.proofRepository + '/blob/main/lean/' : '../lean/';
    for (const [label,url] of [
      ['Map','proof-map.html#proof-node-'+key],
      ['Short paper',alternate.links.Manuscript+'#'+graph[key].anchor],
      ['Technical proof',alternate.links['Technical proof']+'#'+refs.technical[0][0]],
      ['Lean · '+decl,base+file+'#L'+line]
    ]) {
      const link=document.createElement('a');
      link.href=url; link.textContent=label;
      result.querySelector('div').append(link);
    }
  }
  const diagram = $('completed-graph');
  if (!diagram) return;
  const lines = $('completed-lines');
  const buttons = {};
  const uses = Object.fromEntries(Object.keys(graph).map(key => [key, []]));
  const edges = [];
  let selected;
  const keys = Object.keys(graph);

  const openMap = $('expand');
  function sync(key) {
    $('number').textContent = 'STEP ' + String(keys.indexOf(key)+1).padStart(2,'0') + ' / ' + keys.length;
    $('prev').disabled = key===keys[0];
    $('next').disabled = key===keys.at(-1);
    if(openMap) openMap.href = 'proof-map.html#proof-node-' + key;
    $('picker').value = key;
    const pane = diagram.parentElement;
    if(pane.scrollWidth > pane.clientWidth) {
      pane.scrollLeft = buttons[key].offsetLeft + (buttons[key].offsetWidth - pane.clientWidth)/2;
    }
    $('copy').textContent = 'Copy link';
    $('completed-detail').className = 'route-detail route-' + graph[key].branch;
  }
  $('prev').onclick=()=>navigate(keys[keys.indexOf(selected)-1]);
  $('next').onclick=()=>navigate(keys[keys.indexOf(selected)+1]);
  $('picker').onchange=e=>navigate(e.target.value);
  $('copy').onclick=async()=>{
    const url = new URL(location.href);
    url.hash = 'proof-node-'+selected;
    try {
      await navigator.clipboard.writeText(url.href);
      $('copy').textContent='Copied ✓';
    } catch { window.prompt('Copy this link',url.href); }
  };

  for (const [key, node] of Object.entries(graph)) {
    const button = document.createElement('button');
    $('picker').add(new Option(node.title,key));
    button.type = 'button';
    button.id = `proof-node-${key}`;
    button.className = `route-card route-${node.branch}`;
    button.textContent = node.title;
    button.setAttribute('aria-controls', 'completed-detail');
    button.style.setProperty('--row', node.row);
    button.style.setProperty('--column', node.column);
    button.style.setProperty('--span', node.span);
    button.addEventListener('click', () => navigate(key));
    diagram.append(button);
    buttons[key] = button;
    for (const source of node.needs) {
      const path = document.createElementNS('http://www.w3.org/2000/svg', 'path');
      path.classList.add('route-edge');
      lines.append(path);
      edges.push({source, target: key, path});
      uses[source].push(key);
    }
  }

  function navigate(key) {
    history.replaceState(null, '', `#${buttons[key].id}`);
    select(key);
    if(matchMedia('(max-width:1080px)').matches) $('completed-detail').scrollIntoView({block:'nearest'});
  }

  function draw() {
    const origin = diagram.getBoundingClientRect();
    const rects = Object.fromEntries(Object.entries(buttons).map(([key, button]) => [key, button.getBoundingClientRect()]));
    const port = (rect, i, count) => rect.left - origin.left + rect.width * (i + 1) / (count + 1);
    for (const {source, target, path} of edges) {
      const from = rects[source], to = rects[target];
      const parents = graph[target].needs;
      const x = port(from, uses[source].indexOf(target), uses[source].length);
      const end = port(to, parents.indexOf(source), parents.length);
      const y = from.bottom - origin.top + 1;
      const finish = to.top - origin.top - 3;
      if (graph[target].row === graph[source].row + 1) {
        const mid = (y + finish) / 2;
        path.setAttribute('d', `M${x},${y} C${x},${mid} ${end},${mid} ${end},${finish}`);
        continue;
      }
      const blocked = Object.values(rects).some(rect => rect.top >= from.bottom && rect.bottom <= to.top &&
        rect.left <= x + origin.left && x + origin.left <= rect.right);
      const gutter = blocked ? from.right - origin.left + 6 : x;
      path.setAttribute('d', `M${x},${y} C${x},${y + 8} ${gutter},${y + 8} ${gutter},${y + 13} V${finish - 13} C${gutter},${finish - 6} ${end},${finish - 7} ${end},${finish}`);
    }
  }

  function select(key) {
    if (selected === key) return;
    selected = key; sync(key);
    const node = graph[key];
    const neighbors = [...node.needs, ...uses[key]];
    for (const [id, button] of Object.entries(buttons)) {
      button.setAttribute('aria-pressed', String(id === key));
      button.classList.toggle('is-neighbor', neighbors.includes(id));
    }
    for (const {source, target, path} of edges) {
      const active = source === key || target === key;
      path.classList.toggle('is-active', active);
      if (active) lines.append(path);
    }
    $('completed-title').textContent = node.title;
    $('completed-description').textContent = node.detail;
    const reference = $('completed-manuscript');
    reference.href = `${alternate.links.Manuscript}#${encodeURIComponent(node.anchor)}`;
    reference.textContent = node.section;
    const refs = references[key];
    $('technical-links').replaceChildren(...refs.technical.map(([anchor,label]) => {
      const a = document.createElement('a');
      a.href = alternate.links['Technical proof'] + '#' + anchor;
      a.textContent = label;
      return a;
    }));
    $('lean-links').replaceChildren(...refs.lean.map(([file,decl,line]) => {
      const a = document.createElement('a');
      const base = window.proofRepository ? window.proofRepository + '/blob/main/lean/' : '../lean/';
      a.href = base + file + '#L' + line;
      a.textContent = decl + ' · L' + line;
      a.title = file + ' · line ' + line;
      return a;
    }));
    const related = $('completed-neighbors');
    related.replaceChildren();
    for (const [heading, links] of [['Inputs', node.needs], ['Used by', uses[key]]]) {
      if (!links.length) continue;
      const title = document.createElement('h4');
      title.textContent = heading;
      const list = document.createElement('ul');
      for (const id of links) {
        const item = document.createElement('li');
        const button = document.createElement('button');
        button.type = 'button';
        button.className = `route-neighbor route-${graph[id].branch}`;
        button.textContent = graph[id].title;
        button.addEventListener('click', () => {
          navigate(id);
          buttons[id].focus({preventScroll:true});
        });
        item.append(button);
        list.append(item);
      }
      related.append(title, list);
    }
  }

  function selectFromHash() {
    const key = location.hash.startsWith('#proof-node-') ? location.hash.slice(12) : '';
    if (Object.hasOwn(graph, key)) select(key);
    else if (!selected || location.hash === '#alternate') select('weil');
  }

  selectFromHash();
  if(location.hash.startsWith('#proof-node-')) requestAnimationFrame(()=> $('map').scrollIntoView());
  draw();
  new ResizeObserver(draw).observe(diagram);
  window.addEventListener('hashchange', selectFromHash);
})();
