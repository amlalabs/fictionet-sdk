use fictionet::stdlib::codec::{Decode, Step};

/// A test decoder with caller state and explicit decision hooks.
///
/// `before_call` runs before every call to the inner decoder, including calls
/// with empty input or EOF. `after_item` runs only after an item, before it is
/// returned to the driver. It may map the item to include caller observations.
/// To defer a decision until the next call, record it in the caller state.
///
/// The hooks must preserve the [`Decode`] progress contract. In particular,
/// repeated `Need` calls must not change later results. Capacity, held bytes,
/// the decoder name, errors, step variants and consumed counts are forwarded.
///
/// ```
/// use fictionet::stdlib::{
///     codec::{Ending, Lines},
///     test_support::{Scripted, decode_all},
/// };
/// let make = || Scripted::new(
///     Lines::new(32, Ending::Crlf),
///     0usize,
///     |_, _| {},
///     |_, count, item| {
///         *count += 1;
///         (item, *count)
///     },
/// );
/// let (items, failure) = decode_all(make, b"one\r\ntwo\r\n");
/// assert_eq!(failure, None);
/// assert_eq!(items.iter().map(|(_, count)| *count).collect::<Vec<_>>(), [1, 2]);
/// ```
pub struct Scripted<D, S, B, A> {
    decoder: D,
    state: S,
    before_call: B,
    after_item: A,
}

impl<D, S, B, A, T> Scripted<D, S, B, A>
where
    D: Decode,
    B: FnMut(&mut D, &mut S),
    A: FnMut(&mut D, &mut S, D::Item) -> T,
{
    /// Wraps `decoder` with caller `state` and the two decision hooks.
    pub fn new(decoder: D, state: S, before_call: B, after_item: A) -> Self {
        Self {
            decoder,
            state,
            before_call,
            after_item,
        }
    }
}

impl<D, S, B, A, T> Decode for Scripted<D, S, B, A>
where
    D: Decode,
    B: FnMut(&mut D, &mut S),
    A: FnMut(&mut D, &mut S, D::Item) -> T,
{
    type Item = T;
    type Error = D::Error;
    const NAME: &'static str = D::NAME;

    fn capacity(&self) -> usize {
        self.decoder.capacity()
    }

    fn held(&self) -> usize {
        self.decoder.held()
    }

    fn decode(&mut self, bytes: &[u8], eof: bool) -> Result<Step<T>, D::Error> {
        (self.before_call)(&mut self.decoder, &mut self.state);
        let step = self.decoder.decode(bytes, eof)?;
        Ok(step.map(|item| (self.after_item)(&mut self.decoder, &mut self.state, item)))
    }
}

