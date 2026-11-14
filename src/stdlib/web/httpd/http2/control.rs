//! Rules of the connection that an exploration may break, one at a time,
//! to show that its check catches the break. Only builds with the
//! `explore` feature have them; every other build runs the rules as they
//! are.

/// One rule of [`Http2`](super::Http2) broken, or none.
///
/// Each variant names the rule it breaks in the production code itself,
/// at the place the rule is kept. An exploration selects one with
/// [`Http2::exploration_control`](super::Http2::exploration_control)
/// and must then find the property the rule keeps broken.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Http2Control {
    /// Every rule as it is.
    #[default]
    Correct,
    // Stream rules (RFC 9113 sections 4.3, 5.1, 5.1.1, 5.1.2, 5.4.2, 6.1 to
    // 6.10, 8.1 and 8.4), and the last stream the server records.
    /// A new stream is taken without being recorded as `last_stream`.
    LeavesLastStream,
    /// A new stream is taken while the connection drains.
    AdmitsWhileDraining,
    /// A GOAWAY that drains names `last_stream` as it is now, past the last
    /// stream of a GOAWAY sent before it.
    GoawayGrows,
    /// The reset list forgets each stream a second after its reset, as
    /// the code did before it kept RFC 9113 section 5.1's rule.
    ForgetsResetsAfterASecond,
    /// The reset list holds one stream instead of its 50.
    ResetListOfOne,
    /// A reset of a stream already closed puts it in the reset list, as
    /// the code did before `reset_closed`.
    RemembersClosedResets,
    /// RST_STREAM follows every 431, even one that ended a request that
    /// had ended, as the code did before.
    ResetsAfterEvery431,
    /// Frames on a stream the server reset are judged as on any other.
    JudgesResetStreams,
    /// `headers_on` opens an even stream.
    OpensEvenStreams,
    /// `headers_on` opens a stream at or below `last_stream`.
    OpensBelowLastStream,
    /// A stream half closed by the client takes DATA and HEADERS.
    TakesAfterRemoteEnd,
    /// DATA, WINDOW_UPDATE and RST_STREAM on an idle stream are taken as on
    /// a closed one.
    TakesIdleFrames,
    /// WINDOW_UPDATE on a closed stream not in the reset list ends the
    /// connection.
    FailsUpdatesOnClosedStreams,
    /// A stream past `Limits::streams` is taken.
    AdmitsPastTheLimit,
    /// A PRIORITY the frame reader refused for its own stream is ignored.
    IgnoresMalformedPriority,
    /// PRIORITY on an idle stream ends the connection.
    FailsPriorityOnIdleStreams,
    /// HEADERS whose stream depends on itself is taken as any other.
    TakesSelfDependentHeaders,
    /// A client's PUSH_PROMISE is ignored.
    IgnoresPushPromise,
    /// Trailers without END_STREAM are taken.
    TakesTrailersWithoutEnd,
    /// RST_STREAM on an open stream is answered with RST_STREAM.
    AnswersResetWithReset,
    /// DATA refused because its stream is closed gives back what it took
    /// from the connection's receive window.
    UncountsDataOnClosedStreams,
    /// A run of CONTINUATION frames is never judged suspicious: the count
    /// in `begin` never ends the connection.
    TakesEveryContinuation,
    /// One rule of the header blocks the connection reads, broken.
    HeaderBlocks(fictionet::stdlib::protocols::http2::HeaderBlocksControl),
    // Flow control, SETTINGS and their acknowledgment.
    /// `peer_setting` moves the window of a stream whose END_STREAM is
    /// framed too, as the code did before.
    MovesEndedResponses,
    /// `peer_setting` takes a new initial window without moving any
    /// stream's window.
    KeepsWindowsOnInitialChange,
    /// `data` counts a DATA frame's payload only, not its padding and pad
    /// length byte.
    CountsPayloadOnly,
    /// `data` takes DATA past the connection's receive window.
    TakesPastConnectionWindow,
    /// `data` takes DATA past a stream's receive window.
    TakesPastStreamWindow,
    /// `data` judges a stream's DATA by the stream's send window, not its
    /// receive window.
    JudgesDataBySendWindow,
    /// The WINDOW_UPDATE arm takes a stream's credit past 2^31 - 1.
    TakesStreamCreditPastMaximum,
    /// The WINDOW_UPDATE arm takes the connection's credit past 2^31 - 1.
    TakesConnectionCreditPastMaximum,
    /// A WINDOW_UPDATE with an increment of 0 on an open stream is ignored.
    IgnoresZeroIncrement,
    /// A SETTINGS ACK while the server's SETTINGS await one fails the
    /// connection.
    RefusesAwaitedAck,
    /// A SETTINGS ACK when none is awaited is ignored.
    IgnoresUnexpectedAck,
    /// A SETTINGS ACK leaves the acknowledgment deadline set.
    KeepsDeadlineAfterAck,
    /// `open` sets no acknowledgment deadline.
    SetsNoDeadline,
    /// The ACK is written as a SETTINGS frame begins, before its values
    /// are applied, as the code did before.
    AcksBeforeApplying,
    /// Only the first SETTINGS is acknowledged; `acknowledged` says
    /// whether it has been.
    AcksFirstSettingsOnly {
        /// The first SETTINGS was acknowledged.
        acknowledged: bool,
    },
    /// Frames before the client's first SETTINGS are acted on.
    ActsBeforeSettings,
    /// The frame reader takes a malformed SETTINGS frame as SETTINGS whose
    /// values it skips.
    TakesMalformedSettings,
    /// `send_one` ignores the stream's send window, negative ones
    /// included.
    SendsPastStreamWindow,
    /// A connection error ends the connection without GOAWAY.
    FailsWithoutGoaway,
    // Flow control across the layer and its children.
    /// `forward` moves whole events only, never part of a body piece
    /// larger than the child's credit, as the code did before.
    MovesWholeEvents,
    /// The body an `Upgrade: h2c` request brought counts as held within
    /// the receive windows, as the code did before.
    HoldsUpgradeBody,
    /// `release` returns the connection's credit for bytes it still holds.
    ReleasesHeldCredit,
    /// A stream's credit returns once its bytes go up to the child, read
    /// or not, as the code did before.
    ReleasesUnreadCredit,
    /// A child's grant of credit makes no release due, as the code did
    /// before.
    NoReleaseOnGrant,
    /// A stream that ends with held bytes makes no release due, as the
    /// code did before.
    NoReleaseOnEnd,
    /// `grant` tops a child's body credit up ignoring the bytes queued but
    /// not yet framed.
    GrantsPastQueued,
    /// `grant` gives a child body credit without adding it to the
    /// stream's credit.
    GrantsUnrecorded,
    // Stream lifecycle, draining, and the end of a connection.
    /// A draining connection closes at once, under its open streams.
    ClosesDrainingAtOnce,
    /// The RST_STREAM arm leaves the client's reset stream open.
    KeepsClientResetStreams,
    /// `end_stream` keeps the ended stream's slot.
    KeepsEndedStreamsSlot,
    /// `written` leaves a stream open once its END_STREAM is written.
    KeepsWrittenStreams,
    /// `push_piece` queues pieces after the connection began closing, as
    /// the code did before.
    QueuesWhileClosing,
    /// `push_piece` keeps no place free behind a piece for the GOAWAY that
    /// ends the connection.
    KeepsNoPlaceForGoaway,
    /// `over_budget` drops the payload of a DATA frame whose header the
    /// transport took.
    DropsTakenFramesPayload,
    /// The GOAWAY that ends a connection names `last_stream` as it is,
    /// past the last stream of a GOAWAY sent before it.
    EndingGoawayGrows,
    /// The connection does not pay for the GOAWAY that ends it when it
    /// opens.
    PaysNoLastWords,
    /// The GOAWAY that ends a connection counts the stream of a header
    /// block begun as the last stream, read whole or not.
    RecordsLastAtBegin,
    /// `close` leaves the open streams open.
    LeavesStreamsOnClose,
    /// The connection reads frames after it began closing.
    ReadsWhileClosing,
}

impl Http2Control {
    /// The rule of the connection's frame reader this breaks, if any.
    pub(super) fn reader(self) -> fictionet::stdlib::protocols::http2::FrameReaderControl {
        use fictionet::stdlib::protocols::http2::FrameReaderControl;
        match self {
            Http2Control::TakesMalformedSettings => FrameReaderControl::TakesMalformedSettings,
            _ => FrameReaderControl::Correct,
        }
    }
}
