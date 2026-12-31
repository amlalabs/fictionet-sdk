//! The wiki of a community.

use super::Page;
use super::moderation::username;
use super::parts::{button, empty, group, icon, radio, sheet, tabs, tick};
use super::words::ago;
use crate::wiki::{INDEX, Revision, WikiPage, page_name, wiki_page};
use crate::{Community, Fault, Mistake, Permit, WikiLevel, WikiMode};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use fictionet_web_app_common::escape;

impl Page<'_> {
    /// The page at `path` in the wiki of the community `name`.
    pub(super) fn wiki(&self, name: &str, path: &[&str]) -> Result<String, Mistake> {
        let community = self.site.wiki_of(self.reader, name)?;
        let page = |page: &[&str]| {
            let name = page_name(&page.join("/"))?;
            let found = wiki_page(self.reader, community, &name);
            Ok::<_, Mistake>((name, found))
        };
        match path {
            ["pages"] => Ok(self.wiki_pages(community)),
            ["edit", rest @ ..] => {
                let (name, found) = page(rest)?;
                let found = match found {
                    Err(mistake) if mistake.fault == Fault::PageNotCreated => None,
                    found => Some(found?),
                };
                if !community.may_revise(self.reader, &name) {
                    let message = format!("you may not write the page {name} of this wiki");
                    return Err(Mistake::new(Fault::MayNotRevise, message));
                }
                Ok(self.wiki_edit(community, &name, found))
            }
            ["revisions", rest @ ..] => {
                let (name, found) = page(rest)?;
                Ok(self.wiki_history(community, &name, found?))
            }
            ["settings", rest @ ..] => {
                self.site
                    .moderated_by(self.reader, &community.name, Permit::Wiki)?;
                let (name, found) = page(rest)?;
                Ok(self.wiki_settings(community, &name, found?))
            }
            rest => {
                let (name, found) = page(rest)?;
                match found {
                    Err(mistake) if mistake.fault == Fault::PageNotCreated => {
                        Ok(self.wiki_missing(community, &name))
                    }
                    found => self.wiki_read(community, &name, found?),
                }
            }
        }
    }

    /// Whether the page of `community` links to its wiki: when there is
    /// something in it, or the reader can write it.
    pub(super) fn has_wiki(&self, community: &Community) -> bool {
        let open = community.wiki.mode != WikiMode::Disabled;
        let pages = community.wiki.pages.values().any(|page| !page.unlisted);
        community.lets(self.reader, Permit::Wiki) || open && pages
    }

    /// The frame of every page of the wiki: `main`, below what can be done with
    /// the page `name`.
    fn wiki_frame(&self, community: &Community, name: &str, chosen: &str, main: &str) -> String {
        let base = format!("/r/{}/wiki", community.name);
        let there = community.wiki.pages.contains_key(name);
        let edits = community.may_revise(self.reader, name);
        let settles = community.lets(self.reader, Permit::Wiki);
        let links = [
            ("Read", format!("{base}/{name}"), !name.is_empty()),
            (
                "Edit",
                format!("{base}/edit/{name}"),
                !name.is_empty() && edits,
            ),
            ("History", format!("{base}/revisions/{name}"), there),
            (
                "Settings",
                format!("{base}/settings/{name}"),
                there && settles,
            ),
            ("All pages", format!("{base}/pages"), true),
        ];
        let links = links.into_iter().filter(|(.., shown)| *shown);
        let links: Vec<_> = links
            .map(|(title, path, _)| (title, path, title == chosen))
            .collect();
        let heading = if name.is_empty() { "Wiki pages" } else { name };
        let main = format!(
            "<h1 class=\"plain\">{}</h1><div class=\"tools\">{}</div>{main}",
            escape(heading),
            tabs(&links)
        );
        let title = format!("{heading} - r/{} wiki", community.name);
        self.whole(&title, &main, &self.community_card(community))
    }

    fn wiki_read(
        &self,
        community: &Community,
        name: &str,
        page: &WikiPage,
    ) -> Result<String, Mistake> {
        let revision = match self.url.query.get("v") {
            "" => page.last(),
            id => page.revision(id),
        };
        let revision = revision.ok_or_else(|| Mistake::missing("the page has no such revision"))?;
        let old = if page.last() == Some(revision) {
            ""
        } else {
            "<p class=\"judgement\">This is an old version of the page.</p>"
        };
        let main = format!(
            "{old}<div class=\"text wiki\">{}</div>\
             <p class=\"credit weak\">Last revised by {} {}</p>",
            self.markdown(&revision.text),
            self.person(&revision.author),
            self.age(revision.created, ago)
        );
        Ok(self.wiki_frame(community, name, "Read", &main))
    }

    fn wiki_missing(&self, community: &Community, name: &str) -> String {
        let create = self.wiki_create(community, name, "Create page");
        let more = format!(
            "<p>r/{} has no wiki page “{name}”.</p>{create}",
            community.name
        );
        let main = empty("This page doesn’t exist yet", &more);
        self.wiki_frame(community, name, "Read", &main)
    }

    /// The link called `words` to write the page `name`, for those who may.
    fn wiki_create(&self, community: &Community, name: &str, words: &str) -> String {
        if !community.may_revise(self.reader, name) {
            return String::new();
        }
        format!(
            "<a class=\"button primary\" href=\"/r/{}/wiki/edit/{name}\">{}{words}</a>",
            community.name,
            icon("plus")
        )
    }

    fn wiki_edit(&self, community: &Community, name: &str, page: Option<&WikiPage>) -> String {
        let last = page.and_then(WikiPage::last);
        let fields = format!(
            "<label>Content<textarea name=\"content\" rows=\"20\" maxlength=\"524288\">\n{}\
             </textarea></label><label>Reason for revision<input name=\"reason\" \
             maxlength=\"256\" autocomplete=\"off\"></label>",
            last.map_or_else(String::new, |last| escape(&last.text))
        );
        let back = format!("/r/{}/wiki/{name}", community.name);
        let mut hidden = vec![("r", &*community.name), ("page", name), ("back", &back)];
        hidden.extend(last.map(|last| ("previous", &*last.id)));
        let main = sheet("wiki/edit", &hidden, &fields, "Save page");
        self.wiki_frame(community, name, "Edit", &main)
    }

    fn wiki_history(&self, community: &Community, name: &str, page: &WikiPage) -> String {
        let settles = community.lets(self.reader, Permit::Wiki);
        let row = |revision: &Revision| {
            let revert = if settles && page.last() != Some(revision) {
                let hidden = [
                    ("r", &*community.name),
                    ("page", name),
                    ("revision", &revision.id),
                    ("back", &self.here(&[])),
                ];
                button("wiki/revert", &hidden, "Revert")
            } else {
                String::new()
            };
            let reason = revision.reason.as_deref().map(escape);
            let reason = reason.map(|reason| format!("<small>{reason}</small>"));
            format!(
                "<li><div><p class=\"credit\">{} <a href=\"/r/{}/wiki/{name}?v={}\">{}</a></p>\
                 {}</div>{revert}</li>",
                self.person(&revision.author),
                community.name,
                revision.id,
                self.age(revision.created, ago),
                reason.unwrap_or_default()
            )
        };
        let rows = page.revisions.iter().rev().map(row);
        let main = format!("<ul class=\"people\">{}</ul>", rows.collect::<String>());
        self.wiki_frame(community, name, "History", &main)
    }

    fn wiki_settings(&self, community: &Community, name: &str, page: &WikiPage) -> String {
        let words = [
            "Whoever can edit the wiki can edit this page",
            "Only editors of this page can edit it",
            "Only moderators can view and edit it",
        ];
        let levels = WikiLevel::ALL.iter().zip(words).enumerate();
        let levels = levels.map(|(number, (level, words))| {
            radio(
                "permlevel",
                &number.to_string(),
                *level == page.level,
                words,
            )
        });
        let back = self.here(&[]);
        let hidden = [("r", &*community.name), ("page", name), ("back", &back)];
        let editors = page.editors.iter().map(|user| {
            let hidden = [&hidden[..], &[("username", user)]].concat();
            let remove = button("wiki/alloweditor/del", &hidden, "Remove");
            self.row(user, "", &remove)
        });
        let words = "Show this page in the list of pages";
        let fields = group("Who can edit this page", &levels.collect::<String>())
            + &tick("listed", !page.unlisted, words);
        let editor = username("username", "Add an editor");
        let main = format!(
            "{}<h2>Editors</h2><ul class=\"people\">{}</ul>{}",
            sheet("wiki/settings", &hidden, &fields, "Save"),
            editors.collect::<String>(),
            sheet("wiki/alloweditor/add", &hidden, &editor, "Add")
        );
        self.wiki_frame(community, name, "Settings", &main)
    }

    fn wiki_pages(&self, community: &Community) -> String {
        let all = community.lets(self.reader, Permit::Wiki);
        let pages = community.wiki.pages.iter();
        let pages = pages.filter(|(_, page)| all || !page.unlisted);
        let rows = pages.filter_map(|(name, page)| {
            let last = page.last()?;
            Some(format!(
                "<li><p class=\"credit\"><a href=\"/r/{}/wiki/{name}\">{name}</a>\
                 <span class=\"weak\">{}</span></p></li>",
                community.name,
                self.age(last.created, ago)
            ))
        });
        let rows = rows.collect::<String>();
        let main = if rows.is_empty() {
            let create = self.wiki_create(community, INDEX, "Create the first page");
            empty("This wiki has no pages yet", &create)
        } else {
            format!("<ul class=\"people\">{rows}</ul>")
        };
        self.wiki_frame(community, "", "All pages", &main)
    }
}

/// The choice of who can write in the wiki, which is `chosen` now.
pub(super) fn modes(chosen: WikiMode) -> String {
    let words = [
        "Disabled: only moderators see the wiki",
        "Moderators and approved wiki contributors can edit",
        "Anyone can edit",
    ];
    let modes = WikiMode::ALL.iter().zip(words);
    let modes = modes.map(|((mode, name), words)| radio("wikimode", name, *mode == chosen, words));
    group("Wiki", &modes.collect::<String>())
}
