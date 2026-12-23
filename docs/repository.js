const host = location.hostname;
if (host.endsWith('.github.io')) {
  const slug = location.pathname.split('/')[1];
  const repo = 'https://github.com/'+host.split('.')[0]+'/'+(slug && !['paper','audit'].includes(slug) && !slug.endsWith('.html') ? slug : host);
  window.proofRepository = repo;
  for (const a of document.querySelectorAll('[data-git]')) {
    a.href = repo + a.dataset.git;
    a.hidden = false;
  }
  for (const a of document.querySelectorAll('a[href^="../../lean/"]')) {
    a.href = repo+'/blob/main/'+a.getAttribute('href').slice(6);
  }
}
