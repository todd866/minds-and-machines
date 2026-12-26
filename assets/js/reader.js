'use strict';
(() => {
  const $ = selector => document.querySelector(selector);
  const root = document.documentElement;
  const article = $('article');
  const figure = $('#experiment');
  const probe = $('#choices');
  const edit = $('#clear');
  const histories = [
    ['++−−', '++−−', '++−−'],
    ['++−−', '+−−+', '++−−']
  ];
  const signs = row => [...row].map(x => x === '+' || x === '0' ? 1 : -1);
  const pairs = ([a, b, c]) => [a*b, a*c, b*c];
  const sums = rows => {
    const xs = rows.map(signs);
    return [0, 1, 2, 3].map(i => pairs(xs.map(x => x[i])))
      .reduce((a, b) => a.map((x, i) => x + b[i]));
  };
  const learned = histories.map(archive => ({ archive, totals: sums(archive) }));
  const score = (s, p) => 400*s[0]*p[0] + 576*s[1]*p[1] + 400*s[2]*p[2];
  function element(tag, text, parent) {
    const node = document.createElement(tag);
    node.textContent = text;
    parent.append(node);
    return node;
  }
  const traces = $('.traces');
  for (const label of ['Signal', 'Together', 'Offset']) element('b', label, traces);
  ['Left', 'Centre', 'Right'].forEach((label, i) => {
    element('div', label, traces);
    histories.forEach((rows, j) => {
      const row = element('div', '', traces);
      row.className = 'trace';
      row.setAttribute('role', 'img');
      row.setAttribute('aria-label', [j ? 'Offset' : 'Together', label,
        ...signs(rows[i]).map(x => x > 0 ? 'plus' : 'minus')].join(' '));
      for (const c of rows[i]) element('span', c, row).className = c === '+' ? 'plus' : 'minus';
    });
  });
  for (let i = 0; i < 8; i++) {
    const label = element('label', '', probe);
    const input = element('input', '', label);
    input.type = 'radio';
    input.name = 'probe';
    input.value = i.toString(2).padStart(3, '0');
    input.checked = i === 2;
    element('span', input.value, label);
  }
  function render() {
    const word = $('#choices input:checked').value;
    const p = pairs(signs(word));
    // Every test starts with the two intact memories. Clear only the
    // nominated register, leaving the records available for replay.
    const trial = learned.map(({archive, totals}) => ({
      archive, totals: edit.checked ? [0, totals[1], totals[2]] : totals
    }));
    const scores = [
      ...trial.map(m => score(m.totals, p)),
      ...trial.map(m => score(sums(m.archive), p))
    ];
    const outputs = scores.map(s => Number(s < 0));
    document.querySelectorAll('.answers td').forEach((td, i) => {
      td.textContent = outputs[i];
      td.title = 'Weighted sum ' + scores[i] + '. A negative sum gives 1.';
      td.classList.toggle('changed', i < 2 && outputs[i] !== outputs[i + 2]);
    });
    const result = outputs[0] !== outputs[2]
      ? 'For “Together”, the score changes from −896 to 704, flipping 1 to 0. Recomputing still gives −896.'
      : outputs[2] !== outputs[3]
        ? 'Both readers distinguish the histories. Clear the stored total to see which reader uses it.'
        : edit.checked
          ? 'Both readers still agree. This input cannot reveal whether the stored total matters. Try 010 or 101.'
          : 'All four answers agree. The input hides the timing difference. Try 010 or 101.';
    $('#finding').textContent = result;
  }
  function reset() {
    $('#choices input[value="010"]').checked = true;
    edit.checked = false;
    render();
  }
  probe.addEventListener('change', render);
  edit.addEventListener('change', render);
  $('#reset').onclick = reset;
  render();
  figure.hidden = false;
  $('.tools').hidden = false;
  const compact = matchMedia('(max-width:960px)');
  function place() {
    if (compact.matches || root.classList.contains('large')) article.querySelector(':scope > h2').before(figure);
    else $('main').append(figure);
  }
  place();
  compact.addEventListener('change', place);

  const theme = $('#theme');
  const system = matchMedia('(prefers-color-scheme: dark)');
  function appearance(value) {
    theme.value = value;
    root.dataset.theme = value;
    const dark = value === 'dark' || (value === 'system' && system.matches);
    $('#appearance').textContent = dark ? '☀' : '☾';
    try { localStorage.setItem('mm-theme', value); } catch {}
  }
  function changeTheme() {
    appearance($('#appearance').textContent === '☀' ? 'light' : 'dark');
  }
  let preference;
  try { preference = localStorage.getItem('mm-theme'); } catch {}
  appearance(['dark', 'light'].includes(preference) ? preference : 'system');
  theme.onchange = () => appearance(theme.value);
  system.onchange = () => appearance(theme.value);
  $('#appearance').onclick = changeTheme;
  function focusFigure() {
    root.classList.remove('reading');
    figure.scrollIntoView({block:compact.matches ? 'start' : 'nearest'});
    $('#choices input:checked').focus({preventScroll:true});
  }
  function go(id) {
    if (id === 'experiment') focusFigure();
    else document.getElementById(id)?.scrollIntoView();
  }
  document.querySelectorAll('a[href$="#experiment"]').forEach(link => {
    link.onclick = e => {
      if (e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return;
      e.preventDefault();
      if (location.hash !== '#experiment') history.pushState(null, '', '#experiment');
      focusFigure();
    };
  });
  if (location.hash === '#experiment') requestAnimationFrame(focusFigure);
  window.addEventListener('hashchange', () => {
    if (location.hash === '#experiment') focusFigure();
  });

  const bar = $('#find');
  const search = $('#find input');
  let hits = [], current = -1;
  function erase() {
    hits.forEach(m => {
      const owner = m.parentNode;
      m.replaceWith(document.createTextNode(m.textContent));
      owner.normalize();
    });
    hits = [];
    current = -1;
  }
  function findNext(dir) {
    hits[current]?.classList.remove('hit');
    if (hits.length) {
      current = (current + dir + hits.length) % hits.length;
      hits[current].classList.add('hit');
      hits[current].scrollIntoView({block:'center'});
    }
    $('#find output').textContent = (current+1) + '/' + hits.length;
  }
  function match() {
    erase();
    const value = search.value.toLowerCase();
    if (value) {
      const walker = document.createTreeWalker(article, NodeFilter.SHOW_TEXT);
      let node;
      const nodes = [];
      while ((node = walker.nextNode())) if (!node.parentElement.closest('aside')) nodes.push(node);
      for (const n of nodes) {
        let part = n, start;
        while ((start = part.data.toLowerCase().indexOf(value)) !== -1) {
          const a = part.splitText(start);
          part = a.splitText(value.length);
          const m = document.createElement('mark');
          a.replaceWith(m);
          m.append(a);
          hits.push(m);
        }
      }
    }
    findNext(1);
  }
  function find() {
    bar.hidden = false;
    search.focus();
    search.select();
    match();
  }
  function closeFind() { bar.hidden = true; erase(); }
  search.oninput = match;
  const [previous, next, close] = bar.querySelectorAll('button');
  previous.onclick = () => findNext(-1);
  next.onclick = () => findNext(1);
  close.onclick = closeFind;
  const dialog = $('#commands');
  const filter = $('#commands input');
  const actions = $('#actions');
  const sections = ['paper', 'experiment', 'reading-the-paper-with-lean', 'verify-the-proofs'];
  let scale = 1;
  function resize(delta) {
    scale = delta === 0 ? 1 : Math.min(2, Math.max(.8, Math.round((scale+delta)*10)/10));
    root.style.setProperty('--scale', scale);
    root.classList.toggle('large', scale > 1.2);
    place();
  }
  function toggle() {
    if (compact.matches) { focusFigure(); return; }
    root.classList.toggle('reading');
  }
  function scroll(amount) { window.scrollBy({top:amount,behavior:'smooth'}); }
  const commands = [
    ['Article','⌘1', () => go(sections[0])], ['Experiment','⌘2', focusFigure],
    ['Proof guide','⌘3', () => go(sections[2])], ['Verify','⌘4', () => go(sections[3])],
    ['Reset experiment','R', () => { reset(); focusFigure(); }],
    ['Find in article','⌘F',find], ['Toggle dark mode','⇧⌘D',changeTheme],
    ['Toggle experiment sidebar','⌘\\',toggle], ['Larger text','⌘+',() => resize(.1)],
    ['Smaller text','⌘−',() => resize(-.1)], ['Actual size','⌘0',() => resize(0)],
    ['Next section','L',() => section(1)], ['Previous section','H',() => section(-1)]
  ];
  function section(dir) {
    const targets = [article.querySelector('h1'), ...article.querySelectorAll(':scope > h2')];
    const choices = dir > 0 ? targets : targets.reverse();
    choices.find(h => dir*(h.getBoundingClientRect().top - 80) > 8)?.scrollIntoView();
  }
  let index = 0;
  function choose(i) {
    if (!actions.children.length) return;
    index = (i+actions.children.length) % actions.children.length;
    [...actions.children].forEach((btn, j) => btn.setAttribute('aria-current', String(j === index)));
  }
  function list() {
    actions.replaceChildren();
    for (const [name, shortcut, run] of commands) {
      let text = name.toLowerCase(), ok = true;
      for (const c of filter.value.trim().toLowerCase()) {
        if (!text.includes(c)) { ok = false; break; }
        text = text.slice(text.indexOf(c)+1);
      }
      if (!ok) continue;
      const btn = element('button', name, actions);
      element('kbd', shortcut, btn);
      btn.onclick = () => { dialog.close(); run(); };
    }
    choose(0);
  }
  function palette(settings=false) {
    filter.value = '';
    list();
    dialog.showModal();
    (settings ? theme : filter).focus();
  }
  filter.oninput = list;
  $('#menu').onclick = () => palette();
  document.addEventListener('keydown', e => {
    const k = e.key, cmd = e.metaKey || e.ctrlKey;
    function use(f) { e.preventDefault(); f(); }
    if (dialog.open) {
      if (e.target === filter) {
        if (k === 'ArrowDown' || k === 'ArrowUp') use(() => choose(index + (k === 'ArrowDown' ? 1 : -1)));
        if (k === 'Enter') use(() => actions.children[index]?.click());
      }
      return;
    }
    if (k === 'Escape') {
      if (!bar.hidden) use(closeFind);
      else if (window.getSelection()?.toString()) window.getSelection().removeAllRanges();
      else root.classList.remove('reading');
      return;
    }
    if (e.target === search && k === 'Enter') return use(() => findNext(e.shiftKey ? -1 : 1));
    if (cmd) {
      if (k === 'k' || k === '/' || k === ',') return use(() => palette(k === ','));
      if (k === 'f') return use(find);
      if (k === 'D' && e.shiftKey) return use(changeTheme);
      if (k === '\\') return use(toggle);
      if ('+-=0'.includes(k)) return use(() => resize(k === '0' ? 0 : k === '-' ? -.1 : .1));
      if (/^[1-4]$/.test(k)) return use(() => go(sections[Number(k)-1]));
      if (['[',']','{','}','Tab'].includes(k)) return use(() => section(k === '[' || k === '{' || (k === 'Tab' && e.shiftKey) ? -1 : 1));
      return;
    }
    if (e.altKey || e.target.closest('input,select,textarea,button,[contenteditable]')) return;
    if (k === '?' || k === ':') use(() => palette());
    if (k === '/') use(find);
    if (k === 'r') use(reset);
    if (k === 't') use(changeTheme);
    if (k === 'f') use(toggle);
    if (k === 'g' || k === 'G') use(() => window.scrollTo(0, k === 'g' ? 0 : document.body.scrollHeight));
    if (k === 'j' || k === 'k') use(() => scroll(k === 'j' ? 90 : -90));
    if (['h','l','ArrowRight','ArrowLeft'].includes(k)) use(() => section(['h','ArrowLeft'].includes(k) ? -1 : 1));
  });
})();
