//! Lists: posts, comments, messages, communities, and what a search finds.

use super::Page;
use super::discussion::reply;
use super::markdown::outside;
use super::parts::{flair, icon, members, menu, picture, share, tabs, user_path};
use super::words::{ago, capital, compact, counted, date, short, whole_number};
use crate::find::{Listing, Place, SPANS, Sort, Thing, UserPart};
use crate::{Comment, Community, Content, Id, Message, Post, User};
use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use fictionet_web_app_common::{encode, escape};

/// Lists.
impl Page<'_> {
    #[expect(clippy::too_many_lines, reason = "the text of one page")]
    pub(super) fn posts(&self, place: &Place<'_>, sort: Sort, list: &Listing<'_>) -> String {
        let feed = |name: &str, heading: &str| {
            (
                format!("r/{name}"),
                format!("/r/{name}/"),
                format!("<h1 class=\"plain\">{heading}</h1>"),
                self.popular(),
            )
        };
        let (title, path, heading, aside) = match place {
            Place::Front => (
                "Reddit - The heart of the internet".to_owned(),
                "/".to_owned(),
                String::new(),
                self.popular(),
            ),
            Place::All => feed("all", "All"),
            Place::Popular => feed("popular", "Popular"),
            Place::Several(communities) => {
                let names: Vec<_> = communities.iter().map(|c| c.name.as_str()).collect();
                let names = names.join("+");
                feed(&names, &format!("r/{names}"))
            }
            Place::Community(community) => (
                format!("r/{}: {}", community.name, community.title),
                format!("/r/{}/", community.name),
                String::new(),
                self.community_card(community),
            ),
        };
        let sorts = [
            ("Hot", "hot", sort == Sort::Hot),
            ("New", "new", sort == Sort::New),
            ("Top", "top", sort == Sort::Top),
            ("Rising", "rising", sort == Sort::Rising),
        ]
        .map(|(name, last, chosen)| (name, format!("{path}{last}"), chosen));
        let spans = SPANS.map(|(value, name, _)| {
            let chosen = self.url.query.get("t");
            let chosen = if chosen == "all" { "" } else { chosen };
            let path = self.here(&[("t", value), ("after", "")]);
            (name, path, chosen == value)
        });
        let spans = if sort.has_span() {
            menu("Sort by time", &spans)
        } else {
            String::new()
        };
        let empty = "<h2>There are no posts here yet</h2><p>Be the first to write one.</p>";
        let header = match place {
            Place::Community(community) => self.community_header(community),
            _ => String::new(),
        };
        let inside = !header.is_empty();
        // Under Hot the pinned posts of a community come first.
        let pinned = |thing: &&Thing<'_>| matches!(thing, Thing::Post(post) if post.pinned);
        let highlights = if inside && sort == Sort::Hot {
            list.things.iter().take_while(pinned).count()
        } else {
            0
        };
        let (highlights, things) = list.things.split_at(highlights);
        let list = Listing {
            things: things.to_vec(),
            after: list.after,
            before: list.before,
        };
        // With nothing but pinned posts a community is not empty.
        let empty = if highlights.is_empty() { empty } else { "" };
        let main = format!(
            "{heading}<div class=\"sorts\">{}{spans}</div>{}<div class=\"feed\">{}</div>",
            menu("Sort by", &sorts),
            self.highlights(highlights),
            self.list(&list, inside, empty)
        );
        self.under(&header, &title, &main, &aside)
    }

    /// The pinned posts of a community, above its others.
    pub(super) fn highlights(&self, pinned: &[Thing<'_>]) -> String {
        let cards = pinned.iter().map(|&thing| {
            let Thing::Post(post) = thing else {
                return String::new();
            };
            format!(
                "<article id=\"{}\"><h2><a href=\"{}\">{}</a></h2>\
                 <p class=\"weak\">{} • {}</p><div>{}{}</div></article>",
                post.id,
                self.site.path(post.id),
                escape(&post.title),
                counted(post.votes.score(), "vote"),
                counted(post.comments as i64, "comment"),
                self.person(&post.author),
                flair(post)
            )
        });
        let cards: String = cards.collect();
        if cards.is_empty() {
            return cards;
        }
        format!(
            "<details class=\"highlights\" open><summary>{}Community highlights{}</summary>\
             <div>{cards}</div></details>",
            icon("pin"),
            icon("chevron")
        )
    }

    /// The things of `list`, or `empty` when there are none, and the way to
    /// the next page. `inside` one community, posts do not name it.
    pub(super) fn list(&self, list: &Listing<'_>, inside: bool, empty: &str) -> String {
        if list.things.is_empty() && list.after.is_none() && !empty.is_empty() {
            return format!("<div class=\"empty\">{empty}</div>");
        }
        let things = list.things.iter().map(|&thing| match thing {
            Thing::Post(post) => self.post(post, inside),
            Thing::Comment(comment) => self.wrote(comment),
            Thing::Message(message) => self.message(message),
            Thing::Community(community) => self.community(community),
            Thing::User(user) => self.account(user),
        });
        let next = list.after.map(|after| {
            let path = self.here(&[("after", &after.to_string())]);
            format!(
                "<p class=\"more\"><a class=\"button\" href=\"{}\">View more</a></p>",
                escape(&path)
            )
        });
        things.chain(next).collect()
    }

    /// `post` in a list.
    pub(super) fn post(&self, post: &Post, inside: bool) -> String {
        let path = self.site.path(post.id);
        let by = if inside {
            self.person_after("u/", &post.author) + &self.chip(&post.community, &post.author)
        } else {
            format!(
                "<a class=\"name\" href=\"/r/{0}/\">{1}r/{0}</a>",
                post.community,
                self.badge(&post.community)
            )
        };
        let join = self.site.community(&post.community).ok();
        let join = join.filter(|c| !inside && !c.members.contains(self.reader));
        let join = join.map_or_else(String::new, |community| self.join(community, post.id));
        let title = format!(
            "<h2><a href=\"{path}\">{}</a></h2>{}",
            escape(&post.title),
            flair(post)
        );
        let pin = if inside && post.pinned {
            format!("<span class=\"pin\">{}Pinned</span>", icon("pin"))
        } else {
            String::new()
        };
        let body = match &post.content {
            Content::Text(text) => format!(
                "{title}<div class=\"text preview\">{}</div>",
                self.markdown(&short(text))
            ),
            Content::Link(url) => format!(
                "<div class=\"linked\"><div>{title}{}</div>{}</div>",
                outside(url, ""),
                outside(url, " picture")
            ),
            Content::Picture(name) => format!("{title}{}", picture(name, &post.title)),
        };
        format!(
            "<article class=\"post\" id=\"{}\"><div class=\"credit\">{by}\
             <span class=\"dot\"></span>{}{pin}{join}{}</div>{body}{}<div class=\"actions\">{}\
             <a class=\"pill\" href=\"{path}#comments\" aria-label=\"{} comments\">{}{}</a>{}\
             </div></article>",
            post.id,
            self.age(post.created, ago),
            self.options(post.id, &post.author),
            self.judgement(post.id, &post.changes),
            self.votes(post.id, &post.votes),
            post.comments,
            icon("comment"),
            compact(post.comments as i64),
            share(&path, "")
        )
    }

    /// `comment` in a list, away from its post.
    pub(super) fn wrote(&self, comment: &Comment) -> String {
        let path = self.site.path(comment.id);
        let on = self.site.post(comment.post).map(|post| {
            format!(
                "<a class=\"name\" href=\"/r/{0}/\">{1}r/{0}</a><span class=\"dot\"></span>\
                 <a class=\"on\" href=\"{2}\">{3}</a>",
                post.community,
                self.badge(&post.community),
                self.site.path(post.id),
                escape(&post.title)
            )
        });
        let did = if comment.mentions.contains(self.reader) {
            "mentioned you"
        } else if self.site.author(comment.parent) == Some(self.reader)
            && comment.author != self.reader
        {
            match comment.parent {
                Id::Post(_) => "replied to your post",
                _ => "replied to your comment",
            }
        } else {
            "commented"
        };
        format!(
            "<article class=\"wrote\" id=\"{}\"><div class=\"credit\">{}</div>\
             <div class=\"credit\">{} {did} {}</div>\
             <div class=\"text preview\">{}</div>{}\
             <div class=\"actions\">{}<a class=\"pill bare\" href=\"{path}\">{}Reply</a>{}{}\
             </div></article>",
            comment.id,
            on.unwrap_or_default(),
            self.person(&comment.author),
            self.age(comment.created, ago),
            self.markdown(&short(&comment.text)),
            self.judgement(comment.id, &comment.changes),
            self.votes(comment.id, &comment.votes),
            icon("comment"),
            share(&path, " bare"),
            self.options(comment.id, &comment.author),
        )
    }

    pub(super) fn message(&self, message: &Message) -> String {
        format!(
            "<article class=\"wrote\" id=\"{}\"><h2>{}</h2><div class=\"credit\">{}\
             <span class=\"dot\"></span>{}</div><div class=\"text\">{}</div>\
             <div class=\"actions\"><details class=\"answer\">\
             <summary class=\"pill bare\">{}Reply</summary>{}</details></div></article>",
            message.id,
            escape(&message.subject),
            self.other_of(message),
            self.age(message.created, ago),
            self.markdown(&message.text),
            icon("comment"),
            reply(message.id, &self.here(&[]), "Add your reply"),
        )
    }

    /// `community` in a list.
    pub(super) fn community(&self, community: &Community) -> String {
        format!(
            "<article class=\"community\" id=\"{0}\">{1}<div><h2><a href=\"/r/{2}/\">r/{2}</a>\
             </h2><p class=\"weak\">{3}</p><p>{4}</p></div>{5}</article>",
            community.id,
            self.badge(&community.name),
            community.name,
            members(community),
            escape(&community.public_description),
            self.join(community, community.id)
        )
    }

    pub(super) fn communities(&self, list: &Listing<'_>) -> String {
        let main = format!(
            "<h1 class=\"plain\">Explore communities</h1><div class=\"grid\">{}</div>",
            self.list(list, false, "")
        );
        self.whole("Explore communities - Reddit", &main, "")
    }

    /// The newest comments of a place.
    pub(super) fn latest(&self, list: &Listing<'_>) -> String {
        let main = format!(
            "<h1 class=\"plain\">Comments</h1><div class=\"feed\">{}</div>",
            self.list(list, false, "<h2>There are no comments here yet</h2>")
        );
        self.whole("Comments - Reddit", &main, &self.popular())
    }

    pub(super) fn user(&self, user: &User, part: UserPart, list: &Listing<'_>) -> String {
        let path = user_path(&user.name);
        let own = user.name == self.reader;
        let parts = UserPart::ALL.iter();
        let parts = parts.filter(|(its, _)| own || !its.is_private());
        let parts: Vec<_> = parts
            .map(|&(its, value)| {
                let (name, end) = match its {
                    UserPart::Overview => ("Overview".to_owned(), ""),
                    UserPart::Submitted => ("Posts".to_owned(), value),
                    _ => (capital(value), value),
                };
                (name, format!("{path}/{end}"), its == part)
            })
            .collect();
        let parts: Vec<_> = parts
            .iter()
            .map(|(name, path, chosen)| (name.as_str(), path.clone(), *chosen))
            .collect();
        let tabs = tabs(&parts);
        let name = escape(&user.name);
        let empty = if part.is_private() {
            "<h2>Nothing here yet</h2>".to_owned()
        } else {
            format!("<h2>u/{name} has not written anything here yet</h2>")
        };
        let main = format!(
            "<div class=\"profile\">{}<div><h1>{name}</h1><p class=\"weak\">u/{name}</p></div>\
             </div>{tabs}<div class=\"feed\">{}</div>",
            self.face(&user.name),
            self.list(list, false, &empty)
        );
        let (posts, comments) = self.site.karma(user);
        let button = if own {
            "<a class=\"button\" href=\"/submit\">Create Post</a>".to_owned()
        } else {
            format!(
                "<a class=\"button\" href=\"/message/compose?to={}\">{}Send Message</a>",
                encode(&user.name),
                icon("inbox")
            )
        };
        let aside = format!(
            "<section class=\"card\"><div class=\"banner {}\"></div><h2>{name}</h2>{button}\
             <dl class=\"numbers\"><div><dt>{}</dt><dd>Post karma</dd></div>\
             <div><dt>{}</dt><dd>Comment karma</dd></div></dl>\
             <p class=\"fact\">{}Cake day {}</p></section>",
            self.user_tint(&user.name),
            whole_number(posts),
            whole_number(comments),
            icon("cake"),
            date(self.site.date_at(self.now, user.created))
        );
        self.whole(&format!("u/{} - Reddit", user.name), &main, &aside)
    }

    pub(super) fn messages(&self, chosen: &str, list: &Listing<'_>) -> String {
        let tabs = tabs(&[
            ("Inbox", "/message/inbox".to_owned(), chosen == "Inbox"),
            ("Unread", "/message/unread".to_owned(), chosen == "Unread"),
            ("Sent", "/message/sent".to_owned(), chosen == "Sent"),
        ]);
        let empty = "<h2>Nothing here yet</h2><p>Messages and replies show up on this page.</p>";
        let main = format!(
            "<div class=\"heading\"><h1>Messages</h1>\
             <a class=\"button primary\" href=\"/message/compose\">{}New Message</a></div>\
             {tabs}<div class=\"feed\">{}</div>",
            icon("plus"),
            self.list(list, false, empty)
        );
        self.whole(&format!("{chosen} - Reddit"), &main, "")
    }

    /// What a search found.
    pub(super) fn search(&self, list: &Listing<'_>) -> String {
        let query = &self.url.query;
        let tab = |name, value| {
            let chosen = query.get("type") == value;
            (name, self.here(&[("type", value), ("after", "")]), chosen)
        };
        let tabs = tabs(&[
            tab("Posts", ""),
            tab("Communities", "communities"),
            tab("Comments", "comments"),
            tab("People", "people"),
        ]);
        let empty = format!(
            "<h2>We could not find anything for “{}”</h2>\
             <p>Check the spelling, or try fewer words.</p>",
            escape(query.get("q"))
        );
        let results = self.list(list, false, &empty);
        let main = format!("{tabs}<div class=\"feed\">{results}</div>");
        let title = format!("{} - Reddit Search", query.get("q"));
        self.whole(&title, &main, &self.popular())
    }

    /// `user` in a list.
    fn account(&self, user: &User) -> String {
        let (posts, comments) = self.site.karma(user);
        format!(
            "<article class=\"community\" id=\"{}\">{}<div><h2><a href=\"{}\">u/{}</a></h2>\
             <p class=\"weak\">{} karma</p></div></article>",
            user.id,
            self.face(&user.name),
            user_path(&user.name),
            escape(&user.name),
            compact(posts + comments)
        )
    }
}
