//! The page of a post.

use super::Page;
use super::markdown::outside;
use super::parts::{empty, flair, form, icon, menu, picture, share, user_path};
use super::words::{ago, ago_short, capital, compact};
use crate::act::{COMMENT, POST};
use crate::find::{CommentSort, DEPTH, Replies, Shown};
use crate::{Changes, Content, DELETED, Id, Label, Post, Votes};
use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use fictionet_web_app_common::escape;

/// How many levels of replies `style.css` shows on a narrow screen.
const NARROW: usize = 5;

impl Page<'_> {
    #[expect(clippy::too_many_lines, reason = "the text of one page")]
    pub(super) fn comments(
        &self,
        post: &Post,
        sort: CommentSort,
        threads: &Replies<'_>,
        only: bool,
    ) -> String {
        let path = self.site.path(post.id);
        let community = self.site.community(&post.community).ok();
        let shown = self.site.shown(self.reader, post.id);
        let body = match &post.content {
            _ if shown == Shown::Deleted => notice(
                "Sorry, this post was deleted by the person who originally posted it.",
                "",
            ),
            _ if shown == Shown::Removed => notice(
                &format!(
                    "Sorry, this post has been removed by the moderators of r/{}.",
                    post.community
                ),
                "Moderators remove posts from feeds for a variety of reasons, including keeping \
                 communities safe, civil, and true to their purpose.",
            ),
            Content::Text(text) if self.editing(post.id) => self.editor(post.id, text, POST),
            Content::Text(text) => format!("<div class=\"text\">{}</div>", self.markdown(text)),
            Content::Link(url) => outside(url, " card"),
            Content::Picture(name) => picture(name, &post.title),
        };
        let names = CommentSort::ALL.map(|(_, name)| capital(name));
        let sorts = CommentSort::ALL
            .iter()
            .zip(&names)
            .map(|((its, value), name)| {
                // The best first is how a page is without a sort.
                let value = if *its == CommentSort::Best { "" } else { value };
                (name.as_str(), self.here(&[("sort", value)]), *its == sort)
            });
        let sorts: Vec<_> = sorts.collect();
        let answer = if self.site.may_answer(self.reader, post.id).is_ok() {
            reply(post.id, &self.here(&[]), "Join the conversation")
        } else if post.locked {
            notice("Locked post. New comments cannot be posted.", "")
        } else {
            String::new()
        };
        let above = if only {
            format!(
                "<p class=\"alone\">Single comment thread. \
                 <a href=\"{path}\">See full discussion</a></p>"
            )
        } else {
            format!(
                "{answer}<div class=\"sort\">Sort by:{}</div>",
                menu("Sort by", &sorts)
            )
        };
        let below = if threads.shown.is_empty() {
            empty(
                "Be the first to comment",
                "<p>There are no comments on this post yet.</p>",
            )
        } else {
            self.threads(post, threads, 1)
        };
        let author = escape(&post.author);
        let author = if post.author == DELETED {
            author
        } else {
            format!("<a href=\"{}\">{author}</a>", user_path(&post.author))
        };
        let main = format!(
            "<article class=\"post whole\" id=\"{}\"><div class=\"credit\">\
             <a class=\"round back\" href=\"/r/{name}/\" aria-label=\"Back to r/{name}\">{}</a>\
             {}<div><a class=\"name\" href=\"/r/{name}/\">r/{name}</a>\
             <span class=\"dot\"></span>{}{}<br>{author} {}</div>{}</div>\
             <h1>{}</h1>{}{body}{}<div class=\"actions\">{}\
             <a class=\"pill\" href=\"#comments\" aria-label=\"{} comments\">{}{}</a>{}</div>\
             </article><section id=\"comments\" aria-label=\"Comments\">{above}{below}</section>",
            post.id,
            icon("back"),
            self.badge(&post.community),
            self.age(post.created, ago),
            self.changed(&post.changes, ago),
            self.chip(&post.community, &post.author),
            self.options(post.id, &post.author),
            escape(&post.title),
            flair(post),
            self.judgement(post.id, &post.changes),
            self.votes(post.id, &post.votes),
            post.comments,
            icon("comment"),
            compact(post.comments as i64),
            share(&path, ""),
            name = post.community,
        );
        let aside = community.map_or_else(String::new, |community| self.community_card(community));
        let title = format!("{} : r/{}", post.title, post.community);
        self.whole(&title, &main, &aside)
    }

    /// `threads`, whose first comments are on the level `level` of the page.
    #[expect(clippy::too_many_lines, reason = "the text of one comment")]
    pub(super) fn threads(&self, post: &Post, threads: &Replies<'_>, level: usize) -> String {
        let threads = threads.shown.iter().map(|thread| {
            let comment = &*thread.comment;
            let path = self.site.path(comment.id);
            let rest = |class: &str, count: usize| {
                let word = if count == 1 { "reply" } else { "replies" };
                let sign = icon("plus");
                format!("<a class=\"rest{class}\" href=\"{path}\">{sign}{count} more {word}</a>")
            };
            let left = thread.replies.left.len();
            let below = if left > 0 {
                rest("", left)
            } else {
                let replies = self.threads(post, &thread.replies, level + 1);
                if level == NARROW && !replies.is_empty() {
                    rest(" narrow", thread.replies.shown.len()) + &replies
                } else {
                    replies
                }
            };
            // An answer to the last level is not on this page.
            let shown_on = if level < DEPTH {
                &self.here(&[])
            } else {
                &path
            };
            let asker = if comment.author == post.author {
                "<span class=\"asker\">OP</span>"
            } else {
                ""
            };
            let community = self.site.community(&post.community);
            let moderator = if comment.changes.labels.contains(&Label::Distinguished)
                || community.is_ok_and(|c| c.is_moderator(&comment.author))
            {
                "<span class=\"moderator\">MOD</span>"
            } else {
                ""
            };
            let text = match comment.text.as_str() {
                "[deleted]" if comment.author == DELETED => {
                    "<p class=\"gone\">Comment deleted by user</p>".to_owned()
                }
                "[removed]" if comment.author == DELETED => {
                    "<p class=\"gone\">Comment removed by moderator</p>".to_owned()
                }
                text if self.editing(comment.id) => self.editor(comment.id, text, COMMENT),
                text => format!("<div class=\"text\">{}</div>", self.markdown(text)),
            };
            let answer = if self.site.may_answer(self.reader, comment.id).is_ok() {
                format!(
                    "<details class=\"answer\"><summary class=\"pill bare\">{}Reply</summary>{}\
                     </details>",
                    icon("comment"),
                    reply(comment.id, shown_on, "Add your reply")
                )
            } else {
                String::new()
            };
            format!(
                "<details class=\"comment\" id=\"{}\" open><summary>{}{}{asker}{moderator}\
                 <span class=\"dot\"></span><a href=\"{path}\">{}</a>{}\
                 <span class=\"fold\">{}{}</span></summary><div class=\"below\">\
                 {text}{}<div class=\"actions\">{}{answer}{}{}</div>{below}</div></details>",
                comment.id,
                self.person(&comment.author),
                self.chip(&post.community, &comment.author),
                self.age(comment.created, ago_short),
                self.changed(&comment.changes, ago_short),
                icon("minus"),
                icon("plus"),
                self.judgement(comment.id, &comment.changes),
                self.votes(comment.id, &comment.votes),
                share(&path, " bare"),
                self.options(comment.id, &comment.author),
            )
        });
        threads.collect()
    }

    /// What is said of `changes` beside the age of what they were made to.
    fn changed(&self, changes: &Changes, say: fn(i64) -> String) -> String {
        let edited = changes.edited.filter(|_| !changes.deleted);
        edited.map_or_else(String::new, |edited| {
            let age = self.age(edited, say);
            format!("<span class=\"dot\"></span><span>Edited {age}</span>")
        })
    }

    /// The score of `id`, between the buttons to vote on it. The button of
    /// the vote the reader has takes it back.
    pub(super) fn votes(&self, id: Id, votes: &Votes) -> String {
        let vote = votes.of(self.reader);
        let button = |up: bool, dir: &str, label: &str, sign: &str| {
            let cast = vote == Some(up);
            let dir = if cast { "0" } else { dir };
            format!(
                "<button name=\"dir\" value=\"{dir}\" aria-label=\"{label}\" \
                 aria-pressed=\"{cast}\">{}</button>",
                icon(sign)
            )
        };
        let class = match vote {
            Some(true) => " up",
            Some(false) => " down",
            None => "",
        };
        let content = format!(
            "{}<span>{}</span>{}",
            button(true, "1", "Upvote", "up"),
            compact(votes.score()),
            button(false, "-1", "Downvote", "down"),
        );
        let hidden = [("id", &*id.to_string()), ("back", &self.back(id))];
        form(&format!("votes{class}"), "vote", &hidden, &content)
    }

    /// The path to come back to `id` on this page after a form.
    pub(super) fn back(&self, id: Id) -> String {
        format!("{}#{id}", self.here(&[("edit", "")]))
    }
}

/// A notice in place of what is not shown, or cannot be done.
fn notice(what: &str, why: &str) -> String {
    let why = if why.is_empty() {
        String::new()
    } else {
        format!("<p>{why}</p>")
    };
    format!("<div class=\"notice\"><strong>{what}</strong>{why}</div>")
}

/// The form that answers `parent`, and shows the answer on the page `back`.
pub fn reply(parent: Id, back: &str, invitation: &str) -> String {
    let content = format!(
        "<textarea name=\"text\" rows=\"1\" maxlength=\"10000\" required \
         placeholder=\"{invitation}\" aria-label=\"{invitation}\"></textarea>\
         <div><button type=\"reset\" class=\"button\">Cancel</button>\
         <button class=\"button primary\">Comment</button></div>"
    );
    let hidden = [("thing_id", &*parent.to_string()), ("back", back)];
    form("reply", "comment", &hidden, &content)
}
