# Put the proof map online with GitHub Pages

GitHub stores the files. GitHub Pages makes a website from the files in `docs`. GitHub Desktop is the Windows app that sends your local changes to GitHub. You do not need a domain name, a server, Lean or a command prompt to publish this site.

## 1. Look at the website first

Open the release folder in File Explorer. Open **docs**, then double-click **index.html**. Choose **Explore the proof**, click a step, and follow its paper link. Your browser is reading your own files. A link starting with `file:///` works only on your computer.

## 2. Put the prepared folder on GitHub

These instructions assume you are publishing the prepared local Git repository for the first time. If the repository is already on GitHub, skip to step 3.

1. [Create a free GitHub account](https://github.com/signup) if needed and verify your email address.
2. [Install GitHub Desktop](https://desktop.github.com/) and sign in with that account. When asked for your commit email you can choose your GitHub no-reply address.
3. In GitHub Desktop, choose **File → Add local repository… → Choose…**. Select the **jacobi-hilbert-polya** folder containing `docs`, `lean` and `README.md`. Click **Add repository**. Do not select the parent folder. You do not need to create a second repository on the website.
4. In **Changes**, review the files. The public repository will include the Lean code, both manuscripts and the website. Check that you are ready to share everything. Leave the release files selected. Enter **Initial release** in **Summary**, then click **Commit to main**. A commit saves a snapshot on your computer.
5. Click **Publish repository**. For **Name**, use **jacobi-hilbert-polya** or another unused name. Leave **Organization** empty for a personal site.
6. For GitHub Free, clear **Keep this code private**. **This makes the whole repository public.** When ready, click **Publish repository**. This sends your files to GitHub.

## 3. Turn on the website

1. In GitHub Desktop choose **Repository → View on GitHub**. On the website, check that `docs` and `lean` appear side by side.
2. Click **Settings** near the top of the repository. On smaller screens look under **…**. In the left sidebar, under **Code and automation**, click **Pages**.
3. Under **Build and deployment**, set **Source** to **Deploy from a branch**.
4. Under **Branch**, select **main** in the first menu and **/docs** in the second. Click **Save**. Leave the custom domain empty.
5. Wait a few minutes, refresh **Settings → Pages**, then click **Visit site**. Use the exact address GitHub shows you. For example, a user called `alex` with a repository called `jacobi-hilbert-polya` would get `https://alex.github.io/jacobi-hilbert-polya/`.
6. Open the live map. Select **Weil explicit formula** and click **Copy link**. Try that link in a private browser window. Check that the paper and GitHub links open too.

## 4. Highlight the website on your GitHub repository

On your repository’s **Code** tab, find **About** at the right and click the gear icon. Paste the live site address into **Website** or select **Use your GitHub Pages website** if offered. Save. To send visitors directly to the full map, paste the link you copied from the full map instead.

For a clickable README preview, open **README.md** on GitHub, click the pencil, replace the image link destination `docs/proof-map.html#proof-node-weil` with the full public map address, then click **Commit changes**. In GitHub Desktop click **Fetch origin** and **Pull origin** before editing locally again.

## Later updates

Edit the files locally. In GitHub Desktop review **Changes**, enter a short summary, click **Commit to main**, then **Push origin**. Pages will publish updates from `docs` automatically. If you see a 404, check **Settings → Pages** for **main** and **/docs**, verify that `docs/index.html` exists on GitHub, and check the latest Pages deployment in **Actions**.

[GitHub Desktop instructions](https://docs.github.com/en/desktop/adding-and-cloning-repositories/adding-an-existing-project-to-github-using-github-desktop) · [GitHub Pages instructions](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site)
