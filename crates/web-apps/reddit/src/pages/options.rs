//! What a reader can do about a post or a comment, besides voting on it and
//! answering it.

use super::Page;
use super::parts::{form, icon, user_path};
use super::words::escape;
use crate::form::encode;
use crate::{Content, DELETED, Id, Label, Permit};
use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

impl Page<'_> {
    /// The menu of `id`, which `author` wrote.
    pub(super) fn options(&self, id: Id, author: &str) -> String {
        if author == DELETED {
            return String::new();
        }
        let choices = if author == self.reader {
            self.of_its_author(id)
        } else {
            let name = escape(author);
            format!(
                "<a href=\"{}\">More from u/{name}</a>\
                 <a href=\"/message/compose?to={}\">Message u/{name}</a>\
                 <a href=\"/report?id={id}\">Report</a>",
                user_path(author),
                encode(author)
            )
        };
        let choices = self.keeping(id) + &choices;
        let moderation = self.of_a_moderator(id, author);
        format!(
            "<details class=\"menu options\"><summary aria-label=\"Open options\">{}</summary>\
             <nav>{choices}{moderation}</nav></details>",
            icon("dots")
        )
    }

    /// How the reader keeps `id`, or a post out of the way.
    fn keeping(&self, id: Id) -> String {
        let Ok(user) = self.site.user(self.reader) else {
            return String::new();
        };
        let choose = |there: bool, on: (&str, &str), off: (&str, &str)| {
            let (action, name) = if there { off } else { on };
            self.choice(id, action, &[], name)
        };
        let saved = user.saved.contains(&id);
        let save = choose(saved, ("save", "Save"), ("unsave", "Remove from saved"));
        if self.site.post(id).is_none() {
            return save;
        }
        let hidden = user.hidden.contains(&id);
        save + &choose(hidden, ("hide", "Hide"), ("unhide", "Unhide"))
    }

    /// The marks that whoever wrote the post `id`, or keeps order there, can
    /// put on it.
    fn marking(&self, id: Id) -> String {
        let marks = [
            (Label::Nsfw, "marknsfw", "unmarknsfw", "NSFW"),
            (Label::Spoiler, "spoiler", "unspoiler", "spoiler"),
        ];
        let marks = marks.map(|(label, on, off, name)| {
            let marked = self
                .site
                .changes(id)
                .is_some_and(|c| c.labels.contains(&label));
            if marked {
                self.choice(id, off, &[], &format!("Remove {name} tag"))
            } else {
                self.choice(id, on, &[], &format!("Add {name} tag"))
            }
        });
        marks.concat()
    }

    /// What the author of `id` can do about it.
    fn of_its_author(&self, id: Id) -> String {
        let post = self.site.post(id);
        let kind = if post.is_some() { "post" } else { "comment" };
        let edit = if post.is_none_or(|post| matches!(post.content, Content::Text(_))) {
            // On the page of the post it is edited where it stands.
            let page = match self.url.parts()[..] {
                ["r", _, "comments", ..] | ["comments", ..] => {
                    self.here(&[("edit", &id.to_string())])
                }
                _ => format!("{}?edit={id}", self.site.path(id)),
            };
            format!("<a href=\"{}#{id}\">Edit {kind}</a>", escape(&page))
        } else {
            String::new()
        };
        let marks = if post.is_some() {
            self.marking(id)
        } else {
            String::new()
        };
        edit + &marks + &self.choice(id, "del", &[], &format!("Delete {kind}"))
    }

    /// What a moderator can do about `id`, which `author` wrote.
    fn of_a_moderator(&self, id: Id, author: &str) -> String {
        let mut choices = String::new();
        if self.site.may_moderate(self.reader, id, Permit::Posts) {
            choices += &self.of_its_moderator(id, author);
        }
        if self.site.may_moderate(self.reader, id, Permit::Access) {
            choices += &self.banning(id, author);
        }
        if choices.is_empty() {
            return choices;
        }
        format!("<hr><span>Moderation</span>{choices}")
    }

    /// What a moderator of posts can do about `id`.
    fn of_its_moderator(&self, id: Id, author: &str) -> String {
        let mut choices = String::new();
        let removed = self.site.changes(id).is_some_and(|c| c.removed);
        choices += &if removed {
            self.choice(id, "approve", &[], "Approve")
        } else {
            self.choice(id, "remove", &[], "Remove")
        };
        if let Some(post) = self.site.post(id) {
            choices += &if post.locked {
                self.choice(id, "unlock", &[], "Unlock comments")
            } else {
                self.choice(id, "lock", &[], "Lock comments")
            };
            let (state, words) = if post.pinned {
                ("false", "Remove from highlights")
            } else {
                ("true", "Add to highlights")
            };
            choices += &self.choice(id, "set_subreddit_sticky", &[("state", state)], words);
            if author != self.reader {
                choices += &self.marking(id);
            }
        }
        if author == self.reader {
            let changes = self.site.changes(id);
            let marked = changes.is_some_and(|c| c.labels.contains(&Label::Distinguished));
            let (how, words) = if marked {
                ("no", "Undistinguish")
            } else {
                ("yes", "Distinguish as mod")
            };
            choices += &self.choice(id, "distinguish", &[("how", how)], words);
        }
        choices
    }

    /// The button to ban the `author` of `id` where that is, or to let it write
    /// again.
    fn banning(&self, id: Id, author: &str) -> String {
        let on = self.site.post_of(id).map(|post| &post.community);
        let community = on.and_then(|name| self.site.community(name).ok());
        let Some(community) = community.filter(|c| !c.is_moderator(author)) else {
            return String::new();
        };
        let (action, word) = if community.banned.contains(author) {
            ("unfriend", "Unban")
        } else {
            ("friend", "Ban")
        };
        let fields = [("type", "banned"), ("r", &community.name), ("name", author)];
        let word = format!("{word} u/{}", escape(author));
        self.choice(id, action, &fields, &word)
    }

    /// The button that does `action` about `id`, with more `fields`. It is
    /// called `name`.
    pub(super) fn choice(
        &self,
        id: Id,
        action: &str,
        fields: &[(&str, &str)],
        name: &str,
    ) -> String {
        let mut hidden = vec![("id", id.to_string())];
        hidden.extend(fields.iter().map(|&(name, value)| (name, value.to_owned())));
        hidden.push(("back", self.back(id)));
        let hidden: Vec<_> = hidden
            .iter()
            .map(|(name, value)| (*name, &**value))
            .collect();
        form("", action, &hidden, &format!("<button>{name}</button>"))
    }

    /// Whether the reader is editing `id` on this page.
    pub(super) fn editing(&self, id: Id) -> bool {
        self.url.query.get("edit") == id.to_string() && self.site.owns(self.reader, id).is_ok()
    }

    /// The form to edit `id`, which has `text` now and can have `most`
    /// characters.
    pub(super) fn editor(&self, id: Id, text: &str, most: usize) -> String {
        let back = self.back(id);
        let content = format!(
            "<textarea name=\"text\" maxlength=\"{most}\" aria-label=\"Edit\">\n{}</textarea>\
             <div><a class=\"button\" href=\"{}\">Cancel</a>\
             <button class=\"button primary\">Save</button></div>",
            escape(text),
            escape(&back)
        );
        let hidden = [("thing_id", &*id.to_string()), ("back", &back)];
        form("reply editor", "editusertext", &hidden, &content)
    }
}
