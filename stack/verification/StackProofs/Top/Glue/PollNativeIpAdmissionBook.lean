import StackProofs.Top.Glue.PollNativeIpAdmissionReading
import StackProofs.Top.Glue.PollNativeIpAdmissionStages
import IpLayer.Lemmas.Reroute

/-! The owed messages of the IP host, as one book. A message has a number, the writer that
made it, and its last two decisions: the host's reading its source was last allowed by, and
the host's reading and clock that last gave it its next hop. One that left is kept, with the
clock and how it left. A step of the book is a step of the native host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The source of an owed message is one the host sends from. Its family is that of its next hop. -/
def _root_.IpLayerTop.IpAdmissionView.admits (view : IpAdmissionView) (frame : StackBoundary.Frame) : Prop :=
  if frame.nextHop.length = 4 then view.admits4 frame.bytes else view.admits6 frame.bytes

/-- The next hop, in octets, that the reading gives an owed message at `clock`. -/
def _root_.IpLayerTop.IpAdmissionView.hop (view : IpAdmissionView) (clock : U64) (frame : StackBoundary.Frame) :
    Option (List UInt8) :=
  if frame.nextHop.length = 4 then (view.hop4 clock frame.bytes).map fun hop => natBytes 4 hop.val
  else (view.hop6 clock frame.bytes).map fun hop => natBytes 16 hop.val

/-- Two readings have the same settings for one family: `any_ip`, the addresses, the static
routes and the default router. The clock and the learned Redirect are no settings. -/
def _root_.IpLayerTop.IpAdmissionView.SameSettings (family : reasm.Version) (a b : IpAdmissionView) : Prop :=
  a.config.any_ip = b.config.any_ip ∧
  match family with
  | .V4 => a.addresses4 = b.addresses4 ∧ a.routes4 = b.routes4 ∧ a.config.gateway4 = b.config.gateway4
  | .V6 => a.addresses6 = b.addresses6 ∧ a.routes6 = b.routes6 ∧ a.config.gateway6 = b.config.gateway6

theorem _root_.IpLayerTop.IpAdmissionView.SameSettings.refl (family : reasm.Version) (view : IpAdmissionView) :
    view.SameSettings family view := by
  cases family <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem _root_.IpLayerTop.IpAdmissionView.SameSettings.trans {family : reasm.Version} {a b c : IpAdmissionView}
    (first : a.SameSettings family b) (second : b.SameSettings family c) : a.SameSettings family c := by
  cases family <;> exact ⟨first.1.trans second.1, first.2.1.trans second.2.1,
    first.2.2.1.trans second.2.2.1, first.2.2.2.trans second.2.2.2⟩

instance : DecidableEq reasm.Version := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun same => nomatch same)

/-- The family of an owed message: that of its next hop. -/
def owedFamily (frame : StackBoundary.Frame) : reasm.Version :=
  if frame.nextHop.length = 4 then .V4 else .V6

/-- The octets are a whole datagram of the message's family, as the recheck reads them. -/
def WholeOwed (frame : StackBoundary.Frame) : Prop :=
  if frame.nextHop.length = 4 then WellFormed4 frame.bytes ∧ Clean4 frame.bytes
  else 40 ≤ frame.bytes.length ∧ v6Version frame.bytes = 6

/-- An owed message: its number, its writer, the clock and the frame it was made with, its
frame now, the reading that last allowed its source, and the reading and the clock that last
gave its next hop. A reading holds its own clock (`stored`). -/
structure IpOwedEntry where
  id : Nat
  writer : IpOwedWriter
  madeAt : U64
  made : StackBoundary.Frame
  frame : StackBoundary.Frame
  source : IpAdmissionView
  route : IpAdmissionView
  clock : U64

/-- Both decisions hold, and the octets are those the message was made with. -/
structure IpOwedEntry.Decided (entry : IpOwedEntry) : Prop where
  whole : WholeOwed entry.frame
  source : entry.source.admits entry.frame
  route : entry.route.hop entry.clock entry.frame = some entry.frame.nextHop
  bytes : entry.frame.bytes = entry.made.bytes
  tos : entry.frame.tos = entry.made.tos

/-- Both decisions were taken with the settings `view` has for the message's family. -/
def IpOwedEntry.Current (entry : IpOwedEntry) (view : IpAdmissionView) : Prop :=
  entry.source.SameSettings (owedFamily entry.frame) view ∧
    entry.route.SameSettings (owedFamily entry.frame) view

/-- How a message left. -/
inductive IpOwedEnd where
  /-- `emit` wrote it out. -/
  | sent
  /-- `unsent`: the layer below can never take it. -/
  | unsent (why : fictionet_interface_datagrams.SendRefusal)
  /-- A check after a change of the settings found no source or no next hop for it. -/
  | rejected
  /-- It is longer than its path takes now. -/
  | outgrown
  /-- The link cannot reach its next hop. -/
  | unreachable

/-- A message that left: its entry then, how and at which clock, and the host's reading then. -/
structure IpOwedLeft where
  entry : IpOwedEntry
  how : IpOwedEnd
  clock : U64
  reading : IpAdmissionView

/-- The number of messages made so far, those that left, in order, and those still owed,
oldest first. -/
structure IpOwedBook where
  births : Nat
  left : List IpOwedLeft
  pending : List IpOwedEntry

/-- The book of a host that has just been made. -/
def IpOwedBook.empty : IpOwedBook := ⟨0, [], []⟩

/-- The messages that `emit` wrote, in order, each with the host's clock then. -/
def IpOwedBook.sent (book : IpOwedBook) : List (Nat × StackBoundary.Frame) :=
  book.left.filterMap fun gone => match gone.how with
    | .sent => some (gone.clock.val, gone.entry.frame)
    | _ => none

/-- The entry of a message made now. -/
def IpOwedEntry.born (id : Nat) (writer : IpOwedWriter) (view : IpAdmissionView) (clock : U64)
    (frame : StackBoundary.Frame) : IpOwedEntry := ⟨id, writer, clock, frame, frame, view, view, clock⟩

/-- The entry after both decisions were taken again. -/
def IpOwedEntry.decide (entry : IpOwedEntry) (view : IpAdmissionView) (clock : U64)
    (frame : StackBoundary.Frame) : IpOwedEntry :=
  { entry with frame := frame, source := view, route := view, clock := clock }

/-- The entry after one family was checked again: one of the other family stays as it is, one
the reading keeps has both decisions from it, and any other is gone. -/
def IpOwedEntry.recheck (view : IpAdmissionView) (family : reasm.Version) (clock : U64)
    (entry : IpOwedEntry) : Option IpOwedEntry :=
  if owedFamily entry.frame = family then
    (view.recheckBoth clock entry.frame).map (entry.decide view clock)
  else some entry

/-- The book after one family was checked again: each message the reading keeps no more has left. -/
def IpOwedBook.recheck (book : IpOwedBook) (view : IpAdmissionView) (family : reasm.Version)
    (clock : U64) : IpOwedBook where
  births := book.births
  left := book.left ++ (book.pending.filter fun entry => (entry.recheck view family clock).isNone).map
    (⟨·, .rejected, clock, view⟩)
  pending := book.pending.filterMap (IpOwedEntry.recheck view family clock)

/-- What a Redirect leaves of the entry: a new decision on the next hop only. -/
def IpOwedEntry.redirect (view : IpAdmissionView) (clock : U64)
    (gives : IpOwedEntry → Option (List UInt8)) (entry : IpOwedEntry) : IpOwedEntry :=
  match gives entry with
  | some hop => { entry with frame := { entry.frame with nextHop := hop }, route := view, clock := clock }
  | none => entry

/-- The path of an IPv4 datagram, as a Redirect names it. -/
abbrev redirectPath (source destination : U32) (tos : U8) : PathKey :=
  ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩

open scoped Classical in
/-- What a Redirect does with an entry: the new gateway on its own path, the former path's
own next hop, or nothing. -/
noncomputable def redirectGives (path former : PathKey) (gateway : U32) (back : Option U32)
    (entry : IpOwedEntry) : Option (List UInt8) :=
  if OnPath4 entry.frame path then some (natBytes 4 gateway.val)
  else if OnPath4 entry.frame former then back.map fun hop => natBytes 4 hop.val
  else none

/-- One step of the native host inside the call `call`, and of the book, with the check it makes of
the messages already owed, if any. Each step is a literal stage of that call's operation, at the
one host that the native steps before it compute. Every decision is the reading of `host` or of
`after`. -/
inductive IpOwedStep (call : IpCallAt R MB) : StackDifftest.StackHost R MB → IpOwedBook →
    StackDifftest.StackHost R MB → IpOwedBook → List IpOwedCheck → Prop
  /-- No message changes. The settings stay; the clock may move to one of the call's, and a
  learned Redirect may be forgotten. -/
  | quiet {host after : StackDifftest.StackHost R MB} {book : IpOwedBook}
      (stage : IpOwedPause call host after)
      (settings : ∀ family, (ipAdmissionView host).SameSettings family (ipAdmissionView after))
      (moved : after.now = host.now ∨ call.clock after.now)
      (redirect : redirOf after = redirOf host ∨ redirOf after = none) :
      IpOwedStep call host book after book []
  /-- A writer makes one message, at the host's clock: the ring the literal call returned holds
  what it held and then this message, so the message is the one that this writer appended
  (`Owes.unique`: a ring holds one list of messages). -/
  | made {host after : StackDifftest.StackHost R MB} {book : IpOwedBook} {writing : IpOwedWriting R MB}
      (frame : StackBoundary.Frame) (of : writing.Of call host) (ran : writing.Ran host after)
      (held : Owes (ipMem R MB) host.icmp (book.pending.map (·.frame)))
      (appended : Owes (ipMem R MB) after.icmp (book.pending.map (·.frame) ++ [frame]))
      (settings : ipAdmissionView after = ipAdmissionView host)
      (passes : (ipAdmissionView host).recheckBoth host.now frame = some frame) :
      IpOwedStep call host book after { book with
        births := book.births + 1
        pending := book.pending ++ [.born book.births writing.writer (ipAdmissionView host) host.now frame] } []
  /-- The settings of `family` may have changed: its messages are all checked again, at the host
  that this literal transition of the call made and by the check it made there. That each message
  owed at the end of a call is checked with the settings there is `IpOwedBook.At.current`. -/
  | rechecked {host changed after : StackDifftest.StackHost R MB} {book : IpOwedBook} {family : reasm.Version}
      {now : U64} (stage : IpOwedRecheck call family host changed after now) :
      IpOwedStep call host book after
        (book.recheck (ipAdmissionView after) family (core.cmp.impls.OrdU64.max now after.now)) [.family family]
  /-- A Redirect is learned, by the literal `handle_redirect`, from the sender and the message that
  this very call decodes: the messages on its path take its
  gateway, those on the path of the Redirect it replaces take the next hop `back` that the host
  answered for that path, and the others go on as they are. -/
  | redirected {host after : StackDifftest.StackHost R MB} {book : IpOwedBook} {sender : U32}
      {message : Slice U8} {back : Option U32} (of : Redirected call host sender message)
      (learns : redirectLearned host sender message = ok true)
      (ran : v4.handle_redirect (ipMem R MB) host sender message = ok after)
      (settings : ∀ family, (ipAdmissionView host).SameSettings family (ipAdmissionView after))
      (clock : after.now = host.now)
      (former : (if (host.redirect4_set && ((host.redirect4_src != after.redirect4_src ||
            host.redirect4_dst != after.redirect4_dst) || host.redirect4_tos != after.redirect4_tos)) = true then
          Host.next_hop4_for_at (ipMem R MB) { host with redirect4_set := false } host.redirect4_src
            host.redirect4_dst host.redirect4_tos host.now
        else ok none) = ok back)
      (valid : ∀ entry ∈ book.pending, ∀ hop,
        redirectGives (redirectPath after.redirect4_src after.redirect4_dst after.redirect4_tos)
          (redirectPath host.redirect4_src host.redirect4_dst host.redirect4_tos) after.redirect4_gw back entry =
            some hop →
        owedFamily entry.frame = .V4 ∧ (ipAdmissionView after).hop after.now entry.frame = some hop) :
      IpOwedStep call host book after { book with
        pending := book.pending.map (IpOwedEntry.redirect (ipAdmissionView after) after.now
          (redirectGives (redirectPath after.redirect4_src after.redirect4_dst after.redirect4_tos)
            (redirectPath host.redirect4_src host.redirect4_dst host.redirect4_tos) after.redirect4_gw back)) } [.redirect sender message]
  /-- The Redirect this call decodes is not one the host learns from. Nothing is written, and no
  message gets a new decision. -/
  | ignored {host : StackDifftest.StackHost R MB} {book : IpOwedBook} {sender : U32} {message : Slice U8}
      (of : Redirected call host sender message) (ignores : redirectLearned host sender message = ok false)
      (ran : v4.handle_redirect (ipMem R MB) host sender message = ok host) :
      IpOwedStep call host book host book [.redirect sender message]
  /-- `emit`: the oldest message goes out, with its octets, at the host's clock. -/
  | sent {host : StackDifftest.StackHost R MB} {book : IpOwedBook} {entry : IpOwedEntry}
      {rest : List IpOwedEntry} {ring : _} {out written : Slice U8} (oldest : book.pending = entry :: rest)
      (op : call.op = .emit out written)
      (place : ∃ clock, Host.tick (ipMem R MB) call.before.host call.now = ok (clock, host))
      (ran : icmp.Icmp.pop_into (ipMem R MB) host.icmp out = ok (ring, written))
      (octets : wire written.val = entry.frame.bytes) :
      IpOwedStep call host book { host with icmp := ring } { book with
        left := book.left ++ [⟨entry, .sent, host.now, ipAdmissionView host⟩], pending := rest } []
  /-- `unsent`: the oldest message can never go, for the reason this very call was given. -/
  | unsent {host : StackDifftest.StackHost R MB} {book : IpOwedBook} {entry : IpOwedEntry}
      {rest : List IpOwedEntry} {ring : _} {why : fictionet_interface_datagrams.SendRefusal}
      (op : call.op = .unsent why) (place : host = call.before.host) (oldest : book.pending = entry :: rest)
      (ran : icmp.Icmp.pop (ipMem R MB) host.icmp = ok ring) :
      IpOwedStep call host book { host with icmp := ring } { book with
        left := book.left ++ [⟨entry, .unsent why, host.now, ipAdmissionView host⟩], pending := rest } []
  /-- The oldest messages, IPv6 packets, outgrew their path: the literal `front_fitting` drops
  them, against the host's own path MTUs, at the later of the call's clock and the host's. -/
  | outgrown {host : StackDifftest.StackHost R MB} {book : IpOwedBook} {limits : Slice Pmtu6}
      {now : U64} {head : _} {ring : _} (place : Settling call host now)
      (paths : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) host.pmtu6.to_slice
        { «end» := if host.has_pmtu6 then host.path_mtu_entries.2 else 0#usize } = ok limits)
      (ran : icmp.Icmp.front_fitting (ipMem R MB) host.icmp limits host.payload_max.2
        (core.cmp.impls.OrdU64.max now host.now, host.config.path_mtu_expiry_ms.2) = ok (head, ring))
      (lost rest : List IpOwedEntry) (pending : book.pending = lost ++ rest)
      (left : Owes (ipMem R MB) ring (rest.map (·.frame)))
      (six : ∀ entry ∈ lost, v6Version entry.frame.bytes = 6) :
      IpOwedStep call host book { host with icmp := ring } { book with
        left := book.left ++ lost.map (⟨·, .outgrown, host.now, ipAdmissionView host⟩), pending := rest } []
  /-- The link cannot reach `hop`: the messages to it are gone. -/
  | unreachable {host : StackDifftest.StackHost R MB} {book : IpOwedBook} {ring : _}
      (hop : fictionet_core.addresses.Address)
      (op : ∃ notice answer, call.op = .arrive (.Unreachable notice) answer ∧ notice.next_hop = hop)
      (place : host = call.before.host)
      (ran : icmp.Icmp.drop_to (ipMem R MB) host.icmp hop = ok ring) :
      IpOwedStep call host book { host with icmp := ring } { book with
        left := book.left ++ (book.pending.filter fun entry => decide (entry.frame.nextHop = addrOf hop)).map
          (⟨·, .unreachable, host.now, ipAdmissionView host⟩)
        pending := book.pending.filter fun entry => decide (entry.frame.nextHop ≠ addrOf hop) } []

/-- Several steps of one call. After each, the ring of the host reached holds exactly the
messages the book has as owed, so no step can leave out a message or name another. The run lists
the checks and Redirects of its steps, in order. -/
inductive IpOwedRun (call : IpCallAt R MB) : StackDifftest.StackHost R MB → IpOwedBook →
    StackDifftest.StackHost R MB → IpOwedBook → List IpOwedCheck → Prop
  | refl (host : StackDifftest.StackHost R MB) (book : IpOwedBook) : IpOwedRun call host book host book []
  | step {host middle after : StackDifftest.StackHost R MB} {book next last : IpOwedBook}
      {checks more : List IpOwedCheck} (first : IpOwedStep call host book middle next checks)
      (ring : Owes (ipMem R MB) middle.icmp (next.pending.map (·.frame)))
      (rest : IpOwedRun call middle next after last more) : IpOwedRun call host book after last (checks ++ more)

/-- The book is that of the host. -/
structure IpOwedBook.At (book : IpOwedBook) (host : StackDifftest.StackHost R MB) : Prop where
  fits4 : host.v4_len.val ≤ 4
  fits6 : host.v6_len.val ≤ 4
  count : host.icmp.count.val + host.icmp.count.val ≤ Usize.max
  /-- The ring holds exactly the messages owed, in order. -/
  ring : Owes (ipMem R MB) host.icmp (book.pending.map (·.frame))
  /-- Each message made has left once or is owed once, and not both. -/
  names : (book.left.map (·.entry.id) ++ book.pending.map (·.id)).Perm (List.range book.births)
  order : (book.pending.map (·.id)).Pairwise (· < ·)
  /-- Both decisions of each message hold, of those that left too. -/
  decided : ∀ entry ∈ book.pending, entry.Decided
  decidedLeft : ∀ gone ∈ book.left, gone.entry.Decided
  /-- No setting changed since the two decisions without a new check. -/
  current : ∀ entry ∈ book.pending, entry.Current (ipAdmissionView host)
  currentSent : ∀ gone ∈ book.left, gone.how = .sent → gone.entry.Current gone.reading

/-- Some steps of the code from any host with its book: the book goes on, by steps of this call
that make exactly the checks `checks`, the host's clock stays one of the call's, and no message was
sent. Only `emit` sends one. -/
def IpOwedKept (call : IpCallAt R MB) (host after : StackDifftest.StackHost R MB) (checks : List IpOwedCheck := []) :
    Prop :=
  ∀ book : IpOwedBook, book.At host → call.clock host.now →
    ∃ next, IpOwedRun call host book after next checks ∧ next.At after ∧ call.clock after.now ∧ next.sent = book.sent

/-- What left in another way than by `emit` was not sent. -/
theorem IpOwedBook.sent_append (book : IpOwedBook) {births : Nat} {gone : List IpOwedLeft}
    {pending : List IpOwedEntry} (unsent : ∀ one ∈ gone, one.how ≠ .sent) :
    (IpOwedBook.mk births (book.left ++ gone) pending).sent = book.sent := by
  simp only [IpOwedBook.sent, List.filterMap_append]
  refine (congrArg (_ ++ ·) (List.filterMap_eq_nil_iff.mpr fun one listed => ?_)).trans (List.append_nil _)
  split
  · rename_i how; exact (unsent one listed how).elim
  · rfl

theorem IpOwedRun.one {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB} {book next : IpOwedBook}
    {checks : List IpOwedCheck} (step : IpOwedStep call host book after next checks)
    (ring : Owes (ipMem R MB) after.icmp (next.pending.map (·.frame))) :
    IpOwedRun call host book after next checks :=
  (List.append_nil checks) ▸ .step step ring (.refl _ _)

theorem IpOwedRun.trans {call : IpCallAt R MB} {host middle after : StackDifftest.StackHost R MB}
    {book next last : IpOwedBook} {checks more : List IpOwedCheck}
    (first : IpOwedRun call host book middle next checks) (second : IpOwedRun call middle next after last more) :
    IpOwedRun call host book after last (checks ++ more) := by
  induction first with
  | refl => exact second
  | step one ring _ ih => rw [List.append_assoc]; exact .step one ring (ih second)

theorem IpOwedKept.refl (call : IpCallAt R MB) (host : StackDifftest.StackHost R MB) :
    IpOwedKept call host host :=
  fun book here time => ⟨book, .refl _ _, here, time, rfl⟩

private theorem IpOwedKept.join {call : IpCallAt R MB} {host middle after : StackDifftest.StackHost R MB}
    {checks more : List IpOwedCheck} (first : IpOwedKept call host middle checks)
    (second : IpOwedKept call middle after more) : IpOwedKept call host after (checks ++ more) := by
  intro book here time
  obtain ⟨next, run, there, time, none⟩ := first book here time
  obtain ⟨last, rest, done, time, still⟩ := second next there time
  exact ⟨last, run.trans rest, done, time, still.trans none⟩

/-- First some steps that check nothing. -/
theorem IpOwedKept.trans {call : IpCallAt R MB} {host middle after : StackDifftest.StackHost R MB}
    {checks : List IpOwedCheck} (first : IpOwedKept call host middle) (second : IpOwedKept call middle after checks) :
    IpOwedKept call host after checks :=
  first.join second

/-- Last some steps that check nothing. -/
theorem IpOwedKept.andThen {call : IpCallAt R MB} {host middle after : StackDifftest.StackHost R MB}
    {checks : List IpOwedCheck} (first : IpOwedKept call host middle checks) (second : IpOwedKept call middle after) :
    IpOwedKept call host after checks :=
  (List.append_nil checks) ▸ first.join second

/-- What a step needs of the clock can be taken from the host's. -/
theorem IpOwedKept.timed {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB}
    {checks : List IpOwedCheck} (kept : call.clock host.now → IpOwedKept call host after checks) :
    IpOwedKept call host after checks :=
  fun book here time => kept time book here time

end StackGlue.Poll
