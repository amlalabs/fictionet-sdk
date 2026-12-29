//! Why something was not done.

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::String;
use core::error::Error;
use core::fmt;

/// Why something was not done, for whoever asked for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mistake {
    /// What kind of mistake it is.
    pub fault: Fault,
    /// What is wrong, in words for a person.
    pub message: String,
    /// The field of the form that is wrong, by the name that the API has for
    /// it.
    pub(crate) field: Option<&'static str>,
}

/// A kind of mistake: those that Reddit knows, with its own codes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// The request itself is wrong.
    BadRequest,
    /// The token of the request is none, or not good any more.
    Unauthorized,
    /// The app may not do this for the account.
    InsufficientScope,
    /// The account may not do this.
    Forbidden,
    /// The request names what is not there.
    NotFound,
    /// The path does not take the method.
    MethodNotAllowed,
    /// The program made too many requests.
    TooManyRequests,
    /// It does not fit what is there already.
    Conflict,
    /// Only somebody who is logged in can do this.
    UserRequired,
    /// A text is missing.
    NoText,
    /// A text has more characters than so many.
    TooLong(usize),
    /// A value is none of those there are.
    InvalidOption,
    /// A message has no subject.
    NoSubject,
    /// A message is for no user.
    NoUser,
    /// The post to make has no address.
    NoUrl,
    /// The address is none of a site.
    BadUrl,
    /// The file is no picture, or none that is there.
    BadImage,
    /// The post to make has no community.
    SubredditRequired,
    /// There is no such community.
    SubredditNoexist,
    /// The account may not write in the community.
    SubredditNotallowed,
    /// The name of the new community is taken.
    SubredditExists,
    /// The name of the new community is none that one can have.
    BadSrName,
    /// There is no such account.
    UserDoesntExist,
    /// The name of the new account is too short or too long.
    UsernameTooShort,
    /// The name of the new account has characters that none can have.
    UsernameInvalidCharacters,
    /// The name of the new account is taken.
    UsernameTaken,
    /// The password of the new account is too short.
    ShortPassword,
    /// The new password was not written twice the same.
    BadPasswordMatch,
    /// The name and the password are not those of an account.
    WrongPassword,
    /// The account did not write this.
    NotAuthor,
    /// What is answered has been deleted.
    DeletedComment,
    /// Only moderators can answer this.
    ThreadLocked,
    /// This cannot be done to a moderator.
    CantRestrictModerator,
    /// The account may not write to the moderators for now.
    UserMuted,
    /// Only approved users see the community.
    PrivateCommunity,
    /// The community has no wiki.
    WikiDisabled,
    /// The wiki has no such page.
    PageNotCreated,
    /// A page of a wiki cannot have this name.
    InvalidPageName,
    /// The account may not write this page of the wiki.
    MayNotRevise,
    /// Somebody else wrote the page since the account read it.
    EditConflict,
    /// The account is no moderator there.
    NotModerator,
    /// What a moderator may do is not written as it is.
    InvalidPermissions,
    /// The account is a moderator there already.
    AlreadyModerator,
    /// The account is not invited to be a moderator there.
    NoInviteFound,
}

/// The fewest characters that a password has.
pub const PASSWORD: usize = 8;

impl Fault {
    /// The HTTP status of the page that tells it, with its words.
    #[must_use]
    pub const fn status(self) -> (u16, &'static str) {
        match self {
            Self::BadRequest
            | Self::NoText
            | Self::TooLong(_)
            | Self::InvalidOption
            | Self::NoSubject
            | Self::NoUser
            | Self::NoUrl
            | Self::BadUrl
            | Self::BadImage
            | Self::SubredditRequired
            | Self::BadSrName
            | Self::UsernameTooShort
            | Self::UsernameInvalidCharacters
            | Self::ShortPassword
            | Self::BadPasswordMatch
            | Self::InvalidPermissions
            | Self::InvalidPageName
            | Self::NotModerator => (400, "Bad Request"),
            Self::Unauthorized => (401, "Unauthorized"),
            Self::Forbidden
            | Self::PrivateCommunity
            | Self::WikiDisabled
            | Self::MayNotRevise
            | Self::InsufficientScope
            | Self::NoInviteFound
            | Self::UserRequired
            | Self::SubredditNotallowed
            | Self::WrongPassword
            | Self::NotAuthor
            | Self::DeletedComment
            | Self::ThreadLocked
            | Self::UserMuted
            | Self::CantRestrictModerator => (403, "Forbidden"),
            Self::NotFound
            | Self::PageNotCreated
            | Self::SubredditNoexist
            | Self::UserDoesntExist => (404, "Not Found"),
            Self::TooManyRequests => (429, "Too Many Requests"),
            Self::MethodNotAllowed => (405, "Method Not Allowed"),
            Self::Conflict
            | Self::EditConflict
            | Self::SubredditExists
            | Self::UsernameTaken
            | Self::AlreadyModerator => (409, "Conflict"),
        }
    }

    /// What the field `reason` of the answer says, for one that the API tells
    /// with a status.
    pub(crate) const fn reason(self) -> Option<&'static str> {
        Some(match self {
            Self::PrivateCommunity => "private",
            Self::WikiDisabled => "WIKI_DISABLED",
            Self::PageNotCreated => "PAGE_NOT_CREATED",
            Self::InvalidPageName => "INVALID_PAGE_NAME",
            Self::MayNotRevise => "MAY_NOT_REVISE",
            Self::EditConflict => "EDIT_CONFLICT",
            _ => return None,
        })
    }

    /// The code and the words that Reddit's API has for it. `None` for one that
    /// the API tells with nothing but the status.
    #[must_use]
    pub fn code(self) -> Option<(&'static str, String)> {
        let (code, words) = match self {
            Self::BadRequest
            | Self::Unauthorized
            | Self::InsufficientScope
            | Self::Forbidden
            | Self::PrivateCommunity
            | Self::WikiDisabled
            | Self::PageNotCreated
            | Self::InvalidPageName
            | Self::MayNotRevise
            | Self::EditConflict
            | Self::NotFound
            | Self::MethodNotAllowed
            | Self::TooManyRequests
            | Self::Conflict => return None,
            Self::TooLong(most) => {
                return Some(("TOO_LONG", format!("this is too long (max: {most})")));
            }
            Self::UserRequired => ("USER_REQUIRED", "Please log in to do that."),
            Self::NoText => ("NO_TEXT", "we need something here"),
            Self::InvalidOption => ("INVALID_OPTION", "that option is not valid"),
            Self::NoSubject => ("NO_SUBJECT", "please enter a subject"),
            Self::NoUser => ("NO_USER", "please enter a username"),
            Self::NoUrl => ("NO_URL", "a url is required"),
            Self::BadUrl => ("BAD_URL", "you should check that url"),
            Self::BadImage => ("BAD_IMAGE", "image problem"),
            Self::SubredditRequired => ("SUBREDDIT_REQUIRED", "you must specify a subreddit"),
            Self::SubredditNoexist => ("SUBREDDIT_NOEXIST", "that subreddit doesn't exist"),
            Self::SubredditNotallowed => {
                ("SUBREDDIT_NOTALLOWED", "you aren't allowed to post there.")
            }
            Self::SubredditExists => ("SUBREDDIT_EXISTS", "that subreddit already exists"),
            Self::BadSrName => ("BAD_SR_NAME", "that name isn't going to work"),
            Self::UserDoesntExist => ("USER_DOESNT_EXIST", "that user doesn't exist"),
            Self::UsernameTooShort => (
                "USERNAME_TOO_SHORT",
                "username must be between 3 and 20 characters",
            ),
            Self::UsernameInvalidCharacters => (
                "USERNAME_INVALID_CHARACTERS",
                "username must contain only letters, numbers, \"-\", and \"_\"",
            ),
            Self::UsernameTaken => ("USERNAME_TAKEN", "that username is already taken"),
            Self::ShortPassword => {
                let words = format!("the password must be at least {PASSWORD} characters");
                return Some(("SHORT_PASSWORD", words));
            }
            Self::BadPasswordMatch => ("BAD_PASSWORD_MATCH", "passwords do not match"),
            Self::WrongPassword => ("WRONG_PASSWORD", "wrong password"),
            Self::NotAuthor => ("NOT_AUTHOR", "you can't do that"),
            Self::DeletedComment => ("DELETED_COMMENT", "that comment has been deleted"),
            Self::ThreadLocked => ("THREAD_LOCKED", "Comments are locked."),
            Self::UserMuted => ("USER_MUTED", "You have been muted from this subreddit."),
            Self::AlreadyModerator => ("ALREADY_MODERATOR", "that user is already a moderator"),
            Self::NotModerator => ("NOT_MODERATOR", "that user is not a moderator"),
            Self::InvalidPermissions => ("INVALID_PERMISSIONS", "invalid permissions string"),
            Self::NoInviteFound => (
                "NO_INVITE_FOUND",
                "there is no pending invite for that subreddit",
            ),
            Self::CantRestrictModerator => (
                "CANT_RESTRICT_MODERATOR",
                "You can't perform that action because that user is a moderator.",
            ),
        };
        Some((code, words.to_owned()))
    }
}

impl Mistake {
    /// A mistake in no field.
    pub(crate) fn new(fault: Fault, message: impl Into<String>) -> Self {
        Self {
            fault,
            message: message.into(),
            field: None,
        }
    }

    /// The same mistake, made in the field `name`.
    pub(crate) fn of(self, name: &'static str) -> Self {
        Self {
            field: Some(name),
            ..self
        }
    }

    /// The request itself is wrong.
    pub(crate) fn bad(message: impl Into<String>) -> Self {
        Self::new(Fault::BadRequest, message)
    }

    /// The request names what is not there.
    pub(crate) fn missing(message: impl Into<String>) -> Self {
        Self::new(Fault::NotFound, message)
    }

    /// The account may not do this.
    pub(crate) fn forbidden(message: impl Into<String>) -> Self {
        Self::new(Fault::Forbidden, message)
    }

    /// The same mistake, made at `place`.
    pub(crate) fn at(self, place: &str) -> Self {
        Self {
            message: format!("{place}: {}", self.message),
            ..self
        }
    }

    /// The HTTP status of the page that tells it.
    #[must_use]
    pub const fn status(&self) -> u16 {
        self.fault.status().0
    }
}

impl fmt::Display for Mistake {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl Error for Mistake {}
