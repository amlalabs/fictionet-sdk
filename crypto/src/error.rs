#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Length,
    Key,
    Tag,
    Share,
    Signature,
}
