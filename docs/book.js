// コードの図で、版を選ぶと、その版が飛ばす行に印を付ける。
// JavaScript が無くても、切り替えの文字（m != … and）は本文のとおり読める。
for (const fig of document.querySelectorAll('figure.code')) {
  const buttons = [...fig.querySelectorAll('.pick button')];
  if (buttons.length < 2) continue;
  const state = document.createElement('p');
  state.className = 'state';
  state.setAttribute('aria-live', 'polite');
  fig.append(state);
  const pick = name => {
    let skipped = 0;
    for (const line of fig.querySelectorAll('.ln')) {
      const on = name !== 'correct' && line.dataset.mut === name;
      line.classList.toggle('skipped', on);
      if (on) skipped++;
    }
    for (const b of buttons) b.setAttribute('aria-pressed', String(b.dataset.pick === name));
    state.replaceChildren();
    if (name === 'correct') {
      state.textContent = '壊していない版。3 つの検査が全部働きます。';
    } else {
      const b = document.createElement('b');
      b.textContent = name;
      state.append(b, ` を渡した版。印の付いた ${skipped} 行の検査が飛ばされます。`);
    }
  };
  for (const b of buttons) b.addEventListener('click', () => pick(b.dataset.pick));
  pick('correct');
}
