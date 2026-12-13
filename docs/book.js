// コードの図で、版を選ぶと、その版で動きが変わる行に印を付ける。
// JavaScript が無くても、切り替えの文字（m != … や m == …）は本文のとおり読める。
for (const fig of document.querySelectorAll('figure.code')) {
  const buttons = [...fig.querySelectorAll('.pick button')];
  if (buttons.length < 2) continue;
  const state = document.createElement('p');
  state.className = 'state';
  state.setAttribute('aria-live', 'polite');
  fig.append(state);
  const pick = name => {
    let hit = 0;
    for (const line of fig.querySelectorAll('.ln')) {
      const on = name !== 'correct' && line.dataset.mut === name;
      line.classList.toggle('hit', on);
      if (on) hit++;
    }
    for (const b of buttons) b.setAttribute('aria-pressed', String(b.dataset.pick === name));
    state.replaceChildren();
    if (name === 'correct') {
      state.textContent = '壊していない版。';
    } else {
      const b = document.createElement('b');
      b.textContent = name;
      state.append(b, ` を渡した版。印の付いた ${hit} 行で、動きが変わります。`);
    }
  };
  for (const b of buttons) b.addEventListener('click', () => pick(b.dataset.pick));
  pick('correct');
}
