//! Logging in, signing up, and the apps of an account.

use super::Page;
use super::parts::{hidden, radio, sheet, user_path};
use super::words::sentence;
use crate::oauth::Asked;
use crate::{App, AppKind, Mistake};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use fictionet_web_app_common::{encode, escape};

/// What was tried and did not work: the name that was given, and why.
type Tried<'a> = Option<(&'a str, &'a Mistake)>;

impl Page<'_> {
    /// The page to log in, and to go to `dest` after.
    pub(super) fn login(&self, dest: &str, tried: Tried<'_>, remembered: &str) -> String {
        let main = credentials(
            "login",
            "Log In",
            dest,
            tried,
            "current-password",
            remembered,
        );
        let main = format!(
            "{main}<p class=\"weak\">New to Reddit? <a href=\"/register?dest={}\">Sign Up</a></p>",
            encode(dest)
        );
        self.whole("Log In - Reddit", &main, "")
    }

    /// The page to make an account, and to go to `dest` after.
    pub(super) fn register(&self, dest: &str, tried: Tried<'_>) -> String {
        let main = credentials("register", "Sign Up", dest, tried, "new-password", "");
        let main = format!(
            "{main}<p class=\"weak\">Already a redditor? <a href=\"/login?dest={}\">Log In</a></p>",
            encode(dest)
        );
        self.whole("Sign Up - Reddit", &main, "")
    }

    /// The menu of the reader's own account.
    pub(super) fn own(&self) -> String {
        let name = escape(self.reader);
        let path = user_path(self.reader);
        format!(
            "<details class=\"menu options own\"><summary class=\"round\" \
             aria-label=\"Expand user menu\">{}</summary><nav>\
             <a href=\"{path}\"><strong>View Profile</strong><br>\
             <span class=\"weak\">u/{name}</span></a>\
             <a href=\"{path}/saved\">Saved</a><a href=\"/prefs/apps\">Apps</a><hr>\
             <form method=\"post\" action=\"/post/logout\"><button>Log Out</button></form>\
             </nav></details>",
            self.face(self.reader)
        )
    }

    /// The page that asks whether an app may do what it `asked` for.
    pub(super) fn allow(&self, asked: &Asked) -> Result<String, Mistake> {
        let app = asked.app(self.site)?;
        let name = escape(&app.name);
        let scopes = asked.words().map(|words| format!("<li>{words}</li>"));
        let query = &self.url.query;
        let again = query.0.iter().map(|(name, value)| (&**name, &**value));
        let again = hidden(&again.collect::<Vec<_>>());
        let lasts = if asked.permanent {
            "until you take it back"
        } else {
            "for one day"
        };
        let main = format!(
            "<h1 class=\"plain\">{name} would like to connect with your Reddit account</h1>\
             <p>Allow {name}, an app by {}, to do this {lasts}:</p>\
             <ul class=\"allows\">{}</ul>\
             <form class=\"sheet\" method=\"post\" action=\"/api/v1/authorize\">{}\
             <div class=\"end\"><button class=\"button\" name=\"authorize\" value=\"Decline\">\
             Decline</button><button class=\"button primary\" name=\"authorize\" \
             value=\"Allow\">Allow</button></div></form>",
            self.person(&app.developer),
            scopes.collect::<String>(),
            again
        );
        Ok(self.whole(&format!("{name} - Reddit"), &main, ""))
    }

    /// The apps that the reader registered, and the form for another.
    pub(super) fn apps(&self) -> String {
        let apps = self.site.apps().iter();
        let apps = apps.filter(|app| app.developer == self.reader).map(shown);
        let kinds = [
            (
                "script",
                "script",
                "For personal use, by its developer only",
            ),
            ("web", "web app", "Runs on a server"),
            (
                "installed",
                "installed app",
                "Runs on the devices of others",
            ),
        ];
        let kinds = kinds.map(|(value, name, what)| {
            let words = format!("{name}<small>{what}</small>");
            radio("app_type", value, value == "script", &words)
        });
        let fields = format!(
            "<h2>Create application</h2>\
             <label>Name<input name=\"name\" maxlength=\"100\" autocomplete=\"off\" required></label>\
             <label>Redirect URI<input name=\"redirect_uri\" type=\"url\" autocomplete=\"off\">\
             <small>Where people go after they allow your app something.</small></label>{}",
            kinds.concat()
        );
        let main = format!(
            "<h1 class=\"plain\">Developed applications</h1>{}{}",
            apps.collect::<String>(),
            sheet("app", &[], &fields, "Create app")
        );
        self.whole("Apps - Reddit", &main, "")
    }
}

/// `app` with what it logs in with.
fn shown(app: &App) -> String {
    let kind = match app.kind {
        AppKind::Script => "personal use script",
        AppKind::Web => "web app",
        AppKind::Installed => "installed app",
    };
    let secret = if app.secret.is_empty() {
        String::new()
    } else {
        format!(
            "<dt>secret</dt><dd><code>{}</code></dd>",
            escape(&app.secret)
        )
    };
    let redirect = if app.redirect.is_empty() {
        String::new()
    } else {
        format!("<dt>redirect uri</dt><dd>{}</dd>", escape(&app.redirect))
    };
    format!(
        "<article class=\"app\"><h2>{}</h2><p class=\"weak\">{kind}</p>\
         <dl><dt>id</dt><dd><code>{}</code></dd>{secret}{redirect}</dl></article>",
        escape(&app.name),
        escape(&app.id)
    )
}

/// The form for a name and a password. `password` says to a browser which one
/// it is, and `hint` is under it.
fn credentials(
    action: &str,
    title: &str,
    dest: &str,
    tried: Tried<'_>,
    password: &str,
    remembered: &str,
) -> String {
    let hint = if action == "login" {
        ""
    } else {
        "<small>At least 8 characters.</small>"
    };
    let remember = if action == "login" {
        let checked = if remembered.is_empty() {
            ""
        } else {
            " checked"
        };
        format!(
            r#"<label class="choice"><input type="checkbox" name="remember"{checked}>Remember my username</label>"#
        )
    } else {
        String::new()
    };
    let (name, wrong) = tried.map_or((remembered, String::new()), |(name, mistake)| {
        let words = escape(&sentence(&mistake.message));
        let wrong = format!("<p class=\"wrong\" role=\"alert\">{words}</p>");
        (name, wrong)
    });
    let fields = format!(
        "{wrong}<label>Username<input name=\"user\" value=\"{}\" maxlength=\"20\" \
         autocomplete=\"username\" autocapitalize=\"none\" required></label>\
         <label>Password<input type=\"password\" name=\"passwd\" autocomplete=\"{password}\" \
         required>{hint}</label>{remember}",
        escape(name)
    );
    let form = sheet(action, &[("dest", dest)], &fields, title);
    format!("<h1 class=\"plain\">{title}</h1>{form}")
}
