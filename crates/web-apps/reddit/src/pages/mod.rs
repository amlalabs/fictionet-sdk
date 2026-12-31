//! The site for a browser: HTML written on the server.
//!
//! Every control is a link or a form, so the pages work without a script. A
//! form is sent to `/post/` and the name of the action, with the parameters
//! that `/api/` has. Forms for votes, subscriptions and comments say in a
//! field `back` which page of this site to show after.
//!
//! Besides the pages of [`View`] there are `/submit`,
//! `/r/NAME/submit`, `/subreddits/create`, `/message/compose`, `/report`, and
//! `/user/NAME/submitted` and `/user/NAME/comments`.
//!
//! What users wrote is Markdown. [`Page::markdown`] escapes all of it, and
//! the only tags on a page are those written here.

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
mod account;
mod communities;
mod discussion;
mod forms;
mod lists;
mod mail;
mod markdown;
mod moderation;
mod options;
mod parts;
mod wiki;
mod words;

use time::OffsetDateTime;

use fictionet_web_app_common::escape;
pub use markdown::rules;
use parts::{icon, media, user_path};
use words::{date, sentence};

use crate::find::View;
use crate::mail::Folder;
use crate::oauth;
use crate::web::must_log_in;
use crate::{Community, DELETED, Fault, GUEST, Mistake, Permit, Reddit};
use fictionet_web_app_common::{Form, Url, encode};

/// The mark of the site, for the tab of the browser.
const TAB_ICON: &str = "data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' \
    viewBox='0 0 32 32'%3E%3Ccircle cx='16' cy='16' r='16' fill='%23ff4500'/%3E%3Cpath \
    d='M16 7c6 0 10 4 10 9s-4 9-10 9l-8 2 2-5c-3-2-4-4-4-6 0-5 4-9 10-9z' fill='white'/%3E\
    %3C/svg%3E";

/// How many colors `style.css` has for communities and users.
const TINTS: usize = 12;

/// The drawings of the site, which [`icon`] shows by name. The style draws
/// them as lines, but for what has a color of its own here.
const DRAWINGS: &str = include_str!("drawings.svg");

/// How many faces [`DRAWINGS`] has.
const FACES: usize = 6;

/// The page at `url` as `reader`, an account of `site`, sees it at `now`.
pub fn get(
    site: &Reddit,
    reader: &str,
    now: i64,
    url: &Url,
    remembered: &str,
) -> Result<String, Mistake> {
    let page = Page {
        site,
        reader,
        now,
        url,
    };
    match url.parts()[..] {
        ["login"] => Ok(page.login(url.query.get("dest"), None, remembered)),
        ["register"] => Ok(page.register(url.query.get("dest"), None)),
        ["submit" | "report"]
        | ["r", _, "submit"]
        | ["subreddits", "create"]
        | ["message", "compose"]
        | ["prefs", "apps"]
        | ["mail", ..]
        | ["api", "v1", "authorize" | "authorize.compact"]
            if reader == GUEST =>
        {
            Err(must_log_in())
        }
        ["submit"] => Ok(page.submit(url.query.get("sr"))),
        ["r", name, "submit"] => Ok(page.submit(&site.open_to(reader, name)?.name)),
        ["subreddits", "create"] => Ok(page.create()),
        ["message", "compose"] => Ok(page.compose()),
        ["prefs", "apps"] => Ok(page.apps()),
        ["api", ..] => page.allow(&oauth::asked(site, &url.query)?),
        ["r", name, "about", "moderators"] => {
            let community = site.community(name)?;
            // Whoever is invited has to see it to accept.
            if !community.invited.contains_key(reader) {
                site.open_to(reader, name)?;
            }
            Ok(page.moderators(community))
        }
        ["r", name, "about", "edit"] => {
            Ok(page.settings(site.moderated_by(reader, name, Permit::Config)?))
        }
        ["mail", ref path @ ..] => page.mail(path),
        [
            "r",
            name,
            "about",
            part @ ("contributors" | "banned" | "muted"),
        ] => {
            let community = site.moderated_by(reader, name, Permit::Access)?;
            Ok(page.listed(community, part))
        }
        ["r", name, "wiki", ref path @ ..] => page.wiki(name, path),
        ["report"] => page.report(url.query.get("id")),
        _ => Ok(match site.view(reader, now, url)? {
            View::Posts { place, sort, list } => page.posts(&place, sort, &list),
            View::Comments {
                post,
                sort,
                threads,
                only,
            } => page.comments(&post, sort, &threads, only),
            View::User { user, part, list } => page.user(user, part, &list),
            View::Communities { list } => page.communities(&list),
            View::Inbox { list } => page.messages("Inbox", &list),
            View::Mail { title, list } => page.messages(title, &list),
            View::Latest { list } => page.latest(&list),
            View::Sent { list } => page.messages("Sent", &list),
            View::Search { list } => page.search(&list),
            View::Queue { community, list } => page.queue(community, &list),
        }),
    }
}

/// The page that says what was wrong with a request.
pub fn mistake(site: &Reddit, reader: &str, mistake: &Mistake) -> String {
    let page = Page {
        site,
        reader,
        now: 0,
        url: &Url::read("/mistake"),
    };
    let heading = match mistake.status() {
        404 => "Page not found",
        _ if mistake.fault == Fault::PrivateCommunity => "This community is private",
        _ => "Something went wrong",
    };
    let list = if matches!(
        mistake.fault,
        Fault::SubredditNoexist | Fault::PrivateCommunity
    ) {
        "<a class=\"button\" href=\"/subreddits\">Explore communities</a> "
    } else {
        ""
    };
    let main = format!(
        "<div class=\"mistake\">{}<h1>{heading}</h1><p>{}</p>\
         {list}<a class=\"button primary\" href=\"/\">Go to Home</a></div>",
        icon("search"),
        escape(&sentence(&mistake.message))
    );
    page.whole(mistake.fault.status().1, &main, "")
}

/// The page to log in or to sign up, once more after `mistake` in its `form`.
pub fn enter(site: &Reddit, action: &str, form: &Form, mistake: &Mistake) -> String {
    let page = Page {
        site,
        reader: GUEST,
        now: 0,
        url: &Url::read("/login"),
    };
    let tried = Some((form.get("user"), mistake));
    if action == "register" {
        page.register(form.get("dest"), tried)
    } else {
        page.login(form.get("dest"), tried, "")
    }
}

/// `text`, which is Markdown, as HTML.
pub fn markdown(site: &Reddit, text: &str) -> String {
    let page = Page {
        site,
        reader: GUEST,
        now: 0,
        url: &Url::read("/"),
    };
    page.markdown(text)
}

/// Everything a page is made from.
struct Page<'a> {
    site: &'a Reddit,
    reader: &'a str,
    now: i64,
    url: &'a Url,
}

/// The frame of every page.
impl Page<'_> {
    /// The page with `main` in the middle and `aside` to its right.
    fn whole(&self, title: &str, main: &str, aside: &str) -> String {
        self.under("", title, main, aside)
    }

    /// The same below `header`, which is as wide as both.
    fn under(&self, header: &str, title: &str, main: &str, aside: &str) -> String {
        let aside = if aside.is_empty() {
            String::new()
        } else {
            format!("<aside>{aside}</aside>")
        };
        format!(
            "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">\
             <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\
             <meta name=\"color-scheme\" content=\"light dark\"><title>{}</title>\
             <link rel=\"icon\" href=\"{TAB_ICON}\">\
             <link rel=\"stylesheet\" href=\"/static/style.css\">\
             <script type=\"module\" src=\"/static/script.js\"></script></head>\n<body>\n\
             {}\n<div class=\"columns\">\n{}\n<main class=\"content\">{header}<div class=\"middle\">{main}</div>\n\
             {aside}</main></div>\n{DRAWINGS}</body></html>\n",
            escape(title),
            self.top(),
            self.left(),
        )
    }

    /// The bar at the top.
    fn top(&self) -> String {
        let create = match self.url.parts()[..] {
            ["r", name, ..] if self.site.community(name).is_ok() => {
                format!("/r/{}/submit", encode(name))
            }
            _ => "/submit".to_owned(),
        };
        let (scope, invitation) = self.scope().map_or_else(
            || (String::new(), "Find anything".to_owned()),
            |community| {
                let name = &community.name;
                let scope = format!(
                    "<label class=\"scope\"><input type=\"checkbox\" name=\"sr\" value=\"{name}\" \
                     aria-label=\"Only in r/{name}\" checked>{}<span>r/{name}</span>{}</label>",
                    self.badge(name),
                    icon("close")
                );
                (scope, format!("Search in r/{name}"))
            },
        );
        let account = if self.reader == GUEST {
            let dest = match self.url.parts()[..] {
                ["login" | "register" | "mistake"] => "/".to_owned(),
                _ => self.here(&[]),
            };
            format!(
                "<a class=\"button login\" href=\"/login?dest={}\">Log In</a>",
                encode(&dest)
            )
        } else {
            let new = match self.site.unread(self.reader) {
                0 => String::new(),
                new => format!(
                    "<span class=\"new\" title=\"{new} new\">{}</span>",
                    new.min(99)
                ),
            };
            format!(
                "<a class=\"round wide\" href=\"{create}\">{}<span>Create</span></a>\
                 <a class=\"round\" href=\"/message/inbox\" aria-label=\"Open inbox\">{}{new}</a>{}",
                icon("plus"),
                icon("inbox"),
                self.own()
            )
        };
        format!(
            "<header class=\"top\"><button type=\"button\" class=\"round menu\" \
             popovertarget=\"left\" aria-label=\"Open navigation\">{}</button>\
             <a class=\"logo\" href=\"/\" aria-label=\"Home\">{}{}</a>\
             <form class=\"search\" action=\"/search\" role=\"search\">{}{scope}<input type=\"search\" \
             name=\"q\" value=\"{}\" placeholder=\"{invitation}\" aria-label=\"Search Reddit\" \
             required></form><nav aria-label=\"Account\">\
             {account}</nav></header>",
            icon("menu"),
            icon("logo"),
            icon("reddit"),
            icon("search"),
            escape(self.url.query.get("q")),
        )
    }

    /// The community that a search from this page stays in.
    fn scope(&self) -> Option<&Community> {
        let name = match self.url.parts()[..] {
            ["r", name, ..] => name,
            ["search"] => return self.site.scope(&self.url.query),
            _ => return None,
        };
        self.site.community(name).ok()
    }

    /// The feeds and communities to the left. On a small screen the button in
    /// the bar opens it.
    fn left(&self) -> String {
        let parts = self.url.parts();
        let entry = |here: bool, path: &str, sign: &str, name: &str| {
            let here = if here { " aria-current=\"page\"" } else { "" };
            format!("<a href=\"{path}\"{here}>{sign}<span>{name}</span></a>")
        };
        let feeds = [
            entry(
                matches!(parts[..], [] | ["hot" | "new" | "top"]),
                "/",
                &icon("home"),
                "Home",
            ),
            entry(
                matches!(parts[..], ["r", all, ..] if all.eq_ignore_ascii_case("all")),
                "/r/all/",
                &icon("all"),
                "All",
            ),
            entry(
                parts == ["subreddits"],
                "/subreddits",
                &icon("explore"),
                "Explore",
            ),
        ]
        .concat();
        let largest = self.site.largest(self.reader);
        let joined = largest.iter().filter(|c| c.members.contains(self.reader));
        let mut shown: Vec<_> = joined.copied().collect();
        let heading = if shown.is_empty() {
            shown = largest.into_iter().take(8).collect();
            "Popular communities"
        } else {
            "Communities"
        };
        let communities = shown.into_iter().map(|community| {
            let name = &community.name;
            let here = matches!(parts[..], ["r", at, ..] if at.eq_ignore_ascii_case(name));
            let shown = format!("r/{name}");
            entry(here, &format!("/r/{name}/"), &self.badge(name), &shown)
        });
        let create = entry(
            parts == ["subreddits", "create"],
            "/subreddits/create",
            &icon("plus"),
            "Create a community",
        );
        let mail = if self.site.mailed(self.reader).next().is_some() {
            let new = match self.site.new_mail(self.reader, Folder::All) {
                0 => String::new(),
                new => format!(" <span class=\"new\">{new}</span>"),
            };
            let here = parts.first() == Some(&"mail");
            let mail = entry(here, "/mail/all", &icon("inbox"), &format!("Mod Mail{new}"));
            format!(
                "<details open><summary>Moderation{}</summary>{mail}</details>",
                icon("chevron")
            )
        } else {
            String::new()
        };
        format!(
            "<nav class=\"left\" id=\"left\" popover aria-label=\"Main\">{feeds}{mail}\
             <details open><summary>{heading}{}</summary>{create}{}</details></nav>",
            icon("chevron"),
            communities.collect::<String>()
        )
    }

    /// The icon of the community `name`, or the plain one in its color.
    fn badge(&self, name: &str) -> String {
        let icon = self.site.community(name).ok();
        match icon.and_then(|community| community.icon.as_ref()) {
            Some(icon) => format!("<img class=\"badge\" src=\"{}\" alt=\"\">", media(icon)),
            None => format!(
                "<span class=\"badge {}\" aria-hidden=\"true\">r/</span>",
                self.community_tint(name)
            ),
        }
    }

    /// The class of the color of the community `name`. Communities take the
    /// colors in turn, so that few have the same.
    fn community_tint(&self, name: &str) -> String {
        let place = self.site.community_place(name).unwrap_or_default();
        format!("tint-{}", place % TINTS)
    }

    /// The class of the color of the user `name`. Users take them in turn too.
    fn user_tint(&self, name: &str) -> String {
        let place = self.site.user_place(name).unwrap_or_default();
        format!("tint-{}", place % TINTS)
    }

    /// The picture of the user `name`: a face on its color. No two of as many
    /// users as there are faces and colors have the same.
    fn face(&self, name: &str) -> String {
        let place = self.site.user_place(name).unwrap_or_default();
        let face = icon(&format!("face-{}", (place + place / TINTS) % FACES));
        format!(
            "<span class=\"face {}\">{face}</span>",
            self.user_tint(name)
        )
    }

    /// The user `name`, with picture and link.
    fn person(&self, name: &str) -> String {
        self.person_after("", name)
    }

    /// The same with `mark` before the name.
    fn person_after(&self, mark: &str, name: &str) -> String {
        if name == DELETED {
            return format!(
                "<span class=\"name gone\">{}<span>{name}</span></span>",
                icon("gone")
            );
        }
        format!(
            "<a class=\"name\" href=\"{}\">{}<span>{mark}{}</span></a>",
            user_path(name),
            self.face(name),
            escape(name)
        )
    }

    /// The label that the user `name` has in `community`.
    fn chip(&self, community: &str, name: &str) -> String {
        let community = self.site.community(community).ok();
        let flair = community.and_then(|community| community.flairs.get(name));
        flair.map_or_else(String::new, |flair| {
            format!("<span class=\"chip\">{}</span>", escape(flair))
        })
    }

    /// The path and query of this page, with `changes` made to its query. An
    /// empty value takes a name out.
    fn here(&self, changes: &[(&str, &str)]) -> String {
        let path = self.url.path.iter().map(|part| encode(part));
        let mut query = self.url.query.0.clone();
        for &(name, value) in changes {
            query.insert(name.to_owned(), value.to_owned());
        }
        let query = query.iter().filter(|(_, value)| !value.is_empty());
        let query: Vec<_> = query
            .map(|(name, value)| format!("{}={}", encode(name), encode(value)))
            .collect();
        let mark = if query.is_empty() { "" } else { "?" };
        format!(
            "/{}{mark}{}",
            path.collect::<Vec<_>>().join("/"),
            query.join("&")
        )
    }

    /// The age of what was made at `created`, in the words of `say`.
    fn age(&self, created: i64, say: fn(i64) -> String) -> String {
        let created = self.site.date_at(self.now, created);
        let made = OffsetDateTime::from_unix_timestamp(created).ok();
        let whole = made.map_or_else(String::new, |made| {
            let (hour, minute, _) = made.to_hms();
            format!("{} at {hour:02}:{minute:02} UTC", date(created))
        });
        format!(
            "<time title=\"{whole}\">{}</time>",
            say(self.now.saturating_sub(created).max(0))
        )
    }
}
