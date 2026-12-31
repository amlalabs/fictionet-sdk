//! Reasons a site can decline an action.

use core::fmt;

/// A refused change. Its display text is also used in form errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// The user name is unavailable or invalid.
    Username,
    /// There is no such account.
    User,
    /// The account cannot log in.
    Inactive,
    /// A password was wrong.
    Login,
    /// A form was incomplete.
    Fields,
    /// An invalid or duplicate key.
    Key,
    /// There is no such visible paste.
    Missing,
    /// Only the author can do this.
    Owner,
    /// A folder key is unknown or its name is invalid.
    Folder,
    /// Guests have no folders.
    GuestFolder,
    /// The paste has no text.
    Empty,
    /// More than 100 characters.
    Title,
    /// The text exceeds the account size limit.
    Size,
    /// Unknown syntax.
    Format,
    /// Invalid lifetime.
    Expiration,
    /// Invalid exposure, including private for a guest.
    Visibility,
    /// The daily allowance has been used.
    Daily,
    /// The free private paste allowance has been used.
    Private,
    /// The free unlisted allowance has been used.
    Unlisted {
        /// The limit for this submission.
        limit: usize,
    },
    /// A request used GET for a POST endpoint.
    Method,
    /// Unknown API operation.
    Option,
    /// Invalid developer key.
    DeveloperKey,
    /// Missing or unknown login key.
    UserKey,
    /// A new login replaced this key.
    ExpiredKey,
    /// Cannot read this paste through the API.
    View,
    /// Cannot delete this paste through the API.
    Remove,
    /// A dpaste item requires one to 365 days.
    Days,
    /// An HTTP method is unavailable here.
    NotAllowed,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Username => "Invalid or unavailable username.",
            Self::User => "Unknown account.",
            Self::Inactive => "account not active",
            Self::Login => "invalid login",
            Self::Fields => "invalid POST parameters",
            Self::Key => "Invalid or duplicate key.",
            Self::Missing => "Not Found (#404)",
            Self::Owner => "Only the author can do that.",
            Self::Folder => "invalid api_folder_key",
            Self::GuestFolder => "you can't add paste to folder as guest",
            Self::Empty => "api_paste_code was empty",
            Self::Title => "Paste names cannot exceed 100 characters.",
            Self::Size => "maximum paste file size exceeded",
            Self::Format => "invalid api_paste_format",
            Self::Expiration => "invalid api_paste_expire_date",
            Self::Visibility => "invalid api_paste_private",
            Self::Daily => "maximum number of pastes per 24 hours reached",
            Self::Private => "maximum number of 10 private pastes for your free account",
            Self::Unlisted { limit } => {
                return write!(
                    f,
                    "maximum number of {limit} unlisted pastes for your free account"
                );
            }
            Self::Method => "use POST request, not GET",
            Self::Option => "invalid api_option",
            Self::DeveloperKey => "invalid api_dev_key",
            Self::UserKey => "invalid api_user_key",
            Self::ExpiredKey => "invalid or expired api_user_key",
            Self::View => "invalid permission to view this paste or invalid api_paste_key",
            Self::Remove => "invalid permission to remove paste",
            Self::Days => "Expiry must be between 1 and 365 days.",
            Self::NotAllowed => "Method Not Allowed",
        })
    }
}

impl core::error::Error for Error {}
