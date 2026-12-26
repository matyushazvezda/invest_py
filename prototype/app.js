(() => {
  'use strict';

  const sections = {
    overview: ['Мои финансы', 'Обзор'],
    portfolio: ['Счета и активы', 'Основной портфель'],
    iis: ['Отдельный счёт', 'ИИС'],
    goals: ['Стратегия', 'План и цели'],
    payments: ['Денежный поток', 'Выплаты и лестница'],
    history: ['Учёт и данные', 'История и настройки']
  };
  const sidebar = document.getElementById('sidebar');
  const overlay = document.getElementById('overlay');
  const menuButton = document.getElementById('open-menu');
  const closeButton = document.getElementById('close-menu');
  const toast = document.getElementById('toast');
  let toastTimer;

  function showToast(message) {
    window.clearTimeout(toastTimer);
    toast.textContent = message;
    toast.classList.add('visible');
    toastTimer = window.setTimeout(() => toast.classList.remove('visible'), 3400);
  }

  function openMenu() {
    sidebar.classList.add('open');
    overlay.hidden = false;
    document.body.classList.add('menu-open');
    menuButton.setAttribute('aria-expanded', 'true');
    closeButton.focus();
  }

  function closeMenu(returnFocus = false) {
    sidebar.classList.remove('open');
    overlay.hidden = true;
    document.body.classList.remove('menu-open');
    menuButton.setAttribute('aria-expanded', 'false');
    if (returnFocus && window.matchMedia('(max-width: 760px)').matches) menuButton.focus();
  }

  function showSection(id) {
    const sectionId = sections[id] ? id : 'overview';
    document.querySelectorAll('.page').forEach(page => {
      page.hidden = page.id !== `page-${sectionId}`;
    });
    document.querySelectorAll('.nav-link').forEach(link => {
      const active = link.dataset.section === sectionId;
      link.classList.toggle('active', active);
      if (active) link.setAttribute('aria-current', 'page');
      else link.removeAttribute('aria-current');
    });
    document.getElementById('section-eyebrow').textContent = sections[sectionId][0];
    document.getElementById('section-title').textContent = sections[sectionId][1];
    document.title = `${sections[sectionId][1]} — Инвест-дашборд`;
    closeMenu();
    window.scrollTo(0, 0);
  }

  menuButton.addEventListener('click', openMenu);
  closeButton.addEventListener('click', () => closeMenu(true));
  overlay.addEventListener('click', () => closeMenu(true));
  document.addEventListener('keydown', event => {
    if (event.key === 'Escape' && sidebar.classList.contains('open')) closeMenu(true);
  });
  document.querySelectorAll('.nav-link, .sidebar-bottom a').forEach(link => {
    link.addEventListener('click', () => closeMenu());
  });
  window.addEventListener('hashchange', () => showSection(window.location.hash.slice(1)));
  window.addEventListener('resize', () => {
    if (!window.matchMedia('(max-width: 760px)').matches) closeMenu();
  });

  document.querySelectorAll('[data-demo]').forEach(button => {
    button.addEventListener('click', () => showToast(button.dataset.demo));
  });
  document.querySelectorAll('[data-demo-form]').forEach(form => {
    form.addEventListener('submit', event => {
      event.preventDefault();
      showToast('Настройки сохранены в демонстрационном режиме');
    });
  });

  const couponDescriptions = {
    'Февраль': 'В этом месяце купонных выплат по текущим облигациям не было.',
    'Июль': 'В этом месяце купонных выплат по текущим облигациям не было.',
    'Декабрь': 'Купоны поступили от ОФЗ 26240 и Газпром нефть БО-003P.'
  };
  document.querySelectorAll('.chart-bar').forEach(bar => {
    bar.addEventListener('click', () => {
      document.querySelectorAll('.chart-bar').forEach(item => item.classList.remove('active'));
      bar.classList.add('active');
      document.getElementById('coupon-month').textContent = `${bar.dataset.month} 2026`;
      document.getElementById('coupon-value').textContent = bar.dataset.value;
      document.querySelector('.chart-side > p').textContent = couponDescriptions[bar.dataset.month]
        || `Купоны по облигациям ИИС за ${bar.dataset.month.toLowerCase()}.`;
    });
  });

  document.querySelectorAll('.segmented button').forEach(button => {
    button.addEventListener('click', () => {
      const account = button.dataset.account;
      document.querySelectorAll('.segmented button').forEach(item => item.classList.toggle('active', item === button));
      document.querySelectorAll('[data-account-row]').forEach(row => {
        row.hidden = account !== 'all' && row.dataset.accountRow !== account;
      });
    });
  });

  const tabs = Array.from(document.querySelectorAll('[data-tab]'));
  function activateTab(tab) {
    tabs.forEach(item => {
      const active = item === tab;
      item.classList.toggle('active', active);
      item.setAttribute('aria-selected', String(active));
      item.tabIndex = active ? 0 : -1;
      document.getElementById(item.dataset.tab).hidden = !active;
    });
  }
  tabs.forEach((tab, index) => {
    tab.addEventListener('click', () => activateTab(tab));
    tab.addEventListener('keydown', event => {
      if (!['ArrowLeft', 'ArrowRight', 'Home', 'End'].includes(event.key)) return;
      event.preventDefault();
      let nextIndex = index;
      if (event.key === 'ArrowRight') nextIndex = (index + 1) % tabs.length;
      if (event.key === 'ArrowLeft') nextIndex = (index - 1 + tabs.length) % tabs.length;
      if (event.key === 'Home') nextIndex = 0;
      if (event.key === 'End') nextIndex = tabs.length - 1;
      activateTab(tabs[nextIndex]);
      tabs[nextIndex].focus();
    });
  });

  document.getElementById('recalculate-plan').addEventListener('click', () => {
    const input = document.getElementById('plan-amount');
    const amount = Math.max(0, Number(input.value) || 0);
    input.value = String(amount);
    const cushion = Math.min(2550, amount);
    const remainder = amount - cushion;
    const weights = [14760, 15450, 17240];
    const weightTotal = weights.reduce((sum, value) => sum + value, 0);
    const allocations = weights.map(weight => Math.round(remainder * weight / weightTotal / 10) * 10);
    allocations[allocations.length - 1] += remainder - allocations.reduce((sum, value) => sum + value, 0);
    const values = [cushion, ...allocations];
    document.querySelectorAll('.plan-step > strong').forEach((output, index) => {
      output.textContent = `${new Intl.NumberFormat('ru-RU').format(values[index])} ₽`;
    });
    showToast(`План на ${new Intl.NumberFormat('ru-RU').format(amount)} ₽ пересчитан`);
  });

  const goalDialog = document.getElementById('goal-dialog');
  document.getElementById('add-goal').addEventListener('click', () => goalDialog.showModal());
  document.getElementById('goal-form').addEventListener('submit', event => {
    if (event.submitter && event.submitter.value === 'cancel') return;
    const data = new FormData(event.currentTarget);
    const name = String(data.get('name') || '').trim();
    const amount = Number(data.get('amount'));
    const monthly = Number(data.get('monthly'));
    if (!name || amount <= 0 || monthly <= 0) return;
    const months = Math.ceil(amount / monthly);
    const targetDate = new Date(2026, 11 + months, 1);
    const dateLabel = new Intl.DateTimeFormat('ru-RU', { month: 'long', year: 'numeric' }).format(targetDate);
    const card = document.createElement('article');
    card.className = 'card goal-card';
    const icon = document.createElement('span');
    icon.className = 'goal-icon blue-bg-soft';
    icon.innerHTML = '<svg><use href="#i-goals"/></svg>';
    const top = document.createElement('div');
    top.className = 'goal-top';
    top.append(icon);
    const kicker = document.createElement('span');
    kicker.className = 'section-kicker';
    kicker.textContent = 'Новая цель';
    const heading = document.createElement('h3');
    heading.textContent = name;
    const money = document.createElement('div');
    money.className = 'goal-amount';
    const current = document.createElement('strong');
    current.textContent = '0 ₽';
    const target = document.createElement('span');
    target.textContent = `из ${new Intl.NumberFormat('ru-RU').format(amount)} ₽`;
    money.append(current, target);
    const progress = document.createElement('div');
    progress.className = 'progress goal-progress';
    progress.innerHTML = '<i style="width:0%"></i>';
    const percent = document.createElement('div');
    percent.className = 'goal-percent';
    percent.innerHTML = `<b>0%</b><span>осталось ${new Intl.NumberFormat('ru-RU').format(amount)} ₽</span>`;
    const dates = document.createElement('div');
    dates.className = 'goal-dates';
    const planned = document.createElement('div');
    planned.innerHTML = `<span>По плану</span><strong>${dateLabel}</strong><small>взнос ${new Intl.NumberFormat('ru-RU').format(monthly)} ₽/мес</small>`;
    const pace = document.createElement('div');
    pace.innerHTML = `<span>При текущем темпе взносов</span><strong>${dateLabel}</strong><small>без учёта доходности</small>`;
    dates.append(planned, pace);
    const insight = document.createElement('div');
    insight.className = 'goal-insight';
    insight.textContent = 'Дата рассчитана простым делением суммы на взнос, без модельной доходности.';
    card.append(top, kicker, heading, money, progress, percent, dates, insight);
    document.querySelector('.goals-grid').append(card);
    event.currentTarget.reset();
    showToast(`Цель «${name}» добавлена в макет`);
  });

  if (!window.location.hash) history.replaceState(null, '', '#overview');
  showSection(window.location.hash.slice(1));
  window.addEventListener('load', () => window.scrollTo(0, 0), { once: true });
})();
