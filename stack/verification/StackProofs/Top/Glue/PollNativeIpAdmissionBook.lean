import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollNativeIpAdmissionMade
import StackProofs.Top.Glue.PollNativeIpAdmissionMeaning
import IpLayer.Lemmas.Reroute

/-! The owed messages of the IP host, as one book. A message has a number, the writer that
made it, and its last two decisions: the host's reading its source was last allowed by, and
the host's reading and clock that last gave it its next hop. One that left is kept, with the
clock and how it left. A step of the book is a step of the native host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The source of an owed message is one the host sends from. Its family is that of its next hop. -/
def IpAdmissionView.admits (view : IpAdmissionView) (frame : StackBoundary.Frame) : Prop :=
  if frame.nextHop.length = 4 then view.admits4 frame.bytes else view.admits6 frame.bytes

/-- The next hop, in octets, that the reading gives an owed message at `clock`. -/
def IpAdmissionView.hop (view : IpAdmissionView) (clock : U64) (frame : StackBoundary.Frame) :
    Option (List UInt8) :=
  if frame.nextHop.length = 4 then (view.hop4 clock frame.bytes).map fun hop => natBytes 4 hop.val
  else (view.hop6 clock frame.bytes).map fun hop => natBytes 16 hop.val

/-- Two readings have the same settings for one family: `any_ip`, the addresses, the static
routes and the default router. The clock and the learned Redirect are no settings. -/
def IpAdmissionView.SameSettings (family : reasm.Version) (a b : IpAdmissionView) : Prop :=
  a.config.any_ip = b.config.any_ip ∧
  match family with
  | .V4 => a.addresses4 = b.addresses4 ∧ a.routes4 = b.routes4 ∧ a.config.gateway4 = b.config.gateway4
  | .V6 => a.addresses6 = b.addresses6 ∧ a.routes6 = b.routes6 ∧ a.config.gateway6 = b.config.gateway6

theorem IpAdmissionView.SameSettings.refl (family : reasm.Version) (view : IpAdmissionView) :
    view.SameSettings family view := by
  cases family <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem IpAdmissionView.SameSettings.trans {family : reasm.Version} {a b c : IpAdmissionView}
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

/-- The native function that wrote an owed message. -/
inductive IpOwedWriter where
  | echo4 | refused4 | timedOut4
  | echo6 | refused6 | timedOut6 | parameter6
  | igmpReport | igmpLeave | mldReport

/-- `writer` ran at `host` and returned `after`: the literal native call, for some arguments. -/
inductive IpOwedWriter.Ran (host after : StackDifftest.StackHost R MB) : IpOwedWriter → Prop
  | echo4 {header : _} {request : _} {packet : Slice U8}
      (run : v4.echo (ipMem R MB) host header request packet = ok after) : Ran host after .echo4
  | refused4 {now : U64} {cast : _} {packet : Slice U8} {why : Refused}
      (run : v4.refused (ipMem R MB) host now cast packet why = ok after) : Ran host after .refused4
  | timedOut4 {gathered : _} {slot : Usize} {now : U64}
      (run : v4.timed_out (ipMem R MB) host gathered slot now = ok after) : Ran host after .timedOut4
  | echo6 {now : U64} {fragments : Bool} {packet : Slice U8} {answer : _}
      (run : v6.icmp (ipMem R MB) host now fragments packet = ok (answer, after)) : Ran host after .echo6
  | echoWhole6 {header : _} {at_ : Usize} {packet : Slice U8}
      (run : v6.echo_whole (ipMem R MB) host header at_ packet = ok after) : Ran host after .echo6
  | refused6 {now : U64} {cast : _} {packet : Slice U8} {why : Refused}
      (run : v6.refused (ipMem R MB) host now cast packet why = ok after) : Ran host after .refused6
  | timedOut6 {gathered : _} {slot : Usize} {now : U64}
      (run : v6.timed_out (ipMem R MB) host gathered slot now = ok after) : Ran host after .timedOut6
  | parameter6 {now : U64} {cast : _} {packet : Slice U8} {problem : v6.Problem}
      (run : v6.parameter (ipMem R MB) host now cast packet problem = ok after) : Ran host after .parameter6
  | igmpReport {group : U32} {queued : Bool}
      (run : Host.emit_igmp_report (ipMem R MB) host group = ok (queued, after)) : Ran host after .igmpReport
  | igmpLeave {group : U32} {queued : Bool}
      (run : Host.emit_igmp_leave (ipMem R MB) host group = ok (queued, after)) : Ran host after .igmpLeave
  | mldReport {group : U128} {join queued : Bool}
      (run : Host.emit_mld_report (ipMem R MB) host group join = ok (queued, after)) : Ran host after .mldReport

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

/-- The clocks one native call can act at: the one it was given and the one the host had when
it began, each also as `call_time` cuts it. -/
def IpCallClock (asked start clock : U64) : Prop :=
  clock = asked ∨ clock = start ∨ clock.val = min asked.val (U64.max - 1) ∨ clock.val = min start.val (U64.max - 1)

/-- One step of the native host inside a call, and of the book. `clocks` are the clocks of the
call. Every decision is the reading of `host` or of `after`. -/
inductive IpOwedStep (clocks : U64 → Prop) : StackDifftest.StackHost R MB → IpOwedBook →
    StackDifftest.StackHost R MB → IpOwedBook → Prop
  /-- No message changes. The settings stay; the clock may move to one of the call's, and a
  learned Redirect may be forgotten. -/
  | quiet {host after : StackDifftest.StackHost R MB} {book : IpOwedBook}
      (settings : ∀ family, (ipAdmissionView host).SameSettings family (ipAdmissionView after))
      (moved : after.now = host.now ∨ clocks after.now)
      (redirect : redirOf after = redirOf host ∨ redirOf after = none) :
      IpOwedStep clocks host book after book
  /-- A writer makes one message, at the host's clock. -/
  | made {host after : StackDifftest.StackHost R MB} {book : IpOwedBook} {writer : IpOwedWriter}
      (frame : StackBoundary.Frame) (ran : writer.Ran host after)
      (settings : ipAdmissionView after = ipAdmissionView host)
      (passes : (ipAdmissionView host).recheckBoth host.now frame = some frame) :
      IpOwedStep clocks host book after { book with
        births := book.births + 1
        pending := book.pending ++ [.born book.births writer (ipAdmissionView host) host.now frame] }
  /-- The settings of `family` may have changed, to those of `changed`: its messages are all
  checked again there, by the literal `revalidate_owed`, which the code skips on an empty ring.
  `configure` and `set_any_ip` change both families' settings and then check one family after the
  other; that each message owed at the end of a call is checked with the settings there is
  `IpOwedBook.At.current`. -/
  | rechecked {host changed after : StackDifftest.StackHost R MB} {book : IpOwedBook} (family : reasm.Version)
      {now : U64} (time : clocks now) (ring : changed.icmp = host.icmp)
      (ran : Host.revalidate_owed (ipMem R MB) changed now family = ok after ∨
        (changed.icmp.len = 0#usize ∧ after = changed)) :
      IpOwedStep clocks host book after
        (book.recheck (ipAdmissionView after) family (core.cmp.impls.OrdU64.max now after.now))
  /-- A Redirect is learned, by the literal `handle_redirect`: the messages on its path take its
  gateway, those on the path of the Redirect it replaces take the next hop `back` that the host
  answered for that path, and the others go on as they are. -/
  | redirected {host after : StackDifftest.StackHost R MB} {book : IpOwedBook} {sender : U32}
      {message : Slice U8} {back : Option U32}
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
      IpOwedStep clocks host book after { book with
        pending := book.pending.map (IpOwedEntry.redirect (ipAdmissionView after) after.now
          (redirectGives (redirectPath after.redirect4_src after.redirect4_dst after.redirect4_tos)
            (redirectPath host.redirect4_src host.redirect4_dst host.redirect4_tos) after.redirect4_gw back)) }
  /-- `emit`: the oldest message goes out, with its octets, at the host's clock. -/
  | sent {host : StackDifftest.StackHost R MB} {book : IpOwedBook} {entry : IpOwedEntry}
      {rest : List IpOwedEntry} {ring : _} {out written : Slice U8} (oldest : book.pending = entry :: rest)
      (ran : icmp.Icmp.pop_into (ipMem R MB) host.icmp out = ok (ring, written))
      (octets : wire written.val = entry.frame.bytes) :
      IpOwedStep clocks host book { host with icmp := ring } { book with
        left := book.left ++ [⟨entry, .sent, host.now, ipAdmissionView host⟩], pending := rest }
  /-- `unsent`: the oldest message can never go. -/
  | unsent {host : StackDifftest.StackHost R MB} {book : IpOwedBook} {entry : IpOwedEntry}
      {rest : List IpOwedEntry} {ring : _} (why : fictionet_interface_datagrams.SendRefusal)
      (oldest : book.pending = entry :: rest)
      (ran : icmp.Icmp.pop (ipMem R MB) host.icmp = ok ring) :
      IpOwedStep clocks host book { host with icmp := ring } { book with
        left := book.left ++ [⟨entry, .unsent why, host.now, ipAdmissionView host⟩], pending := rest }
  /-- The oldest messages, IPv6 packets, outgrew their path: the literal `front_fitting` drops
  them, against the path MTUs it reads. -/
  | outgrown {host : StackDifftest.StackHost R MB} {book : IpOwedBook} {limits : Slice Pmtu6}
      {clock : U64 × U64} {head : _} {ring : _}
      (ran : icmp.Icmp.front_fitting (ipMem R MB) host.icmp limits host.payload_max.2 clock = ok (head, ring))
      (lost rest : List IpOwedEntry) (pending : book.pending = lost ++ rest)
      (left : Owes (ipMem R MB) ring (rest.map (·.frame)))
      (six : ∀ entry ∈ lost, v6Version entry.frame.bytes = 6) :
      IpOwedStep clocks host book { host with icmp := ring } { book with
        left := book.left ++ lost.map (⟨·, .outgrown, host.now, ipAdmissionView host⟩), pending := rest }
  /-- The link cannot reach `hop`: the messages to it are gone. -/
  | unreachable {host : StackDifftest.StackHost R MB} {book : IpOwedBook} {ring : _}
      (hop : fictionet_core.addresses.Address)
      (ran : icmp.Icmp.drop_to (ipMem R MB) host.icmp hop = ok ring) :
      IpOwedStep clocks host book { host with icmp := ring } { book with
        left := book.left ++ (book.pending.filter fun entry => decide (entry.frame.nextHop = addrOf hop)).map
          (⟨·, .unreachable, host.now, ipAdmissionView host⟩)
        pending := book.pending.filter fun entry => decide (entry.frame.nextHop ≠ addrOf hop) }

/-- Several steps of one call. -/
inductive IpOwedRun (clocks : U64 → Prop) : StackDifftest.StackHost R MB → IpOwedBook →
    StackDifftest.StackHost R MB → IpOwedBook → Prop
  | refl (host : StackDifftest.StackHost R MB) (book : IpOwedBook) : IpOwedRun clocks host book host book
  | step {host middle after : StackDifftest.StackHost R MB} {book next last : IpOwedBook}
      (first : IpOwedStep clocks host book middle next) (rest : IpOwedRun clocks middle next after last) :
      IpOwedRun clocks host book after last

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

/-- A step of the code from any host with its book: the book goes on, by steps of this call, the
host's clock stays one of the call's, and no message was sent. Only `emit` sends one. -/
def IpOwedKept (clocks : U64 → Prop) (host after : StackDifftest.StackHost R MB) : Prop :=
  ∀ book : IpOwedBook, book.At host → clocks host.now →
    ∃ next, IpOwedRun clocks host book after next ∧ next.At after ∧ clocks after.now ∧ next.sent = book.sent

/-- What left in another way than by `emit` was not sent. -/
theorem IpOwedBook.sent_append (book : IpOwedBook) {births : Nat} {gone : List IpOwedLeft}
    {pending : List IpOwedEntry} (unsent : ∀ one ∈ gone, one.how ≠ .sent) :
    (IpOwedBook.mk births (book.left ++ gone) pending).sent = book.sent := by
  simp only [IpOwedBook.sent, List.filterMap_append]
  refine (congrArg (_ ++ ·) (List.filterMap_eq_nil_iff.mpr fun one listed => ?_)).trans (List.append_nil _)
  split
  · rename_i how; exact (unsent one listed how).elim
  · rfl

theorem IpOwedRun.one {clocks : U64 → Prop} {host after : StackDifftest.StackHost R MB} {book next : IpOwedBook}
    (step : IpOwedStep clocks host book after next) : IpOwedRun clocks host book after next :=
  .step step (.refl _ _)

theorem IpOwedRun.trans {clocks : U64 → Prop} {host middle after : StackDifftest.StackHost R MB}
    {book next last : IpOwedBook} (first : IpOwedRun clocks host book middle next)
    (second : IpOwedRun clocks middle next after last) : IpOwedRun clocks host book after last := by
  induction first with
  | refl => exact second
  | step one _ ih => exact .step one (ih second)

theorem IpOwedKept.refl (clocks : U64 → Prop) (host : StackDifftest.StackHost R MB) :
    IpOwedKept clocks host host :=
  fun book here time => ⟨book, .refl _ _, here, time, rfl⟩

theorem IpOwedKept.trans {clocks : U64 → Prop} {host middle after : StackDifftest.StackHost R MB}
    (first : IpOwedKept clocks host middle) (second : IpOwedKept clocks middle after) :
    IpOwedKept clocks host after := by
  intro book here time
  obtain ⟨next, run, there, time, none⟩ := first book here time
  obtain ⟨last, more, done, time, still⟩ := second next there time
  exact ⟨last, run.trans more, done, time, still.trans none⟩

/-- What a step needs of the clock can be taken from the host's. -/
theorem IpOwedKept.timed {clocks : U64 → Prop} {host after : StackDifftest.StackHost R MB}
    (kept : clocks host.now → IpOwedKept clocks host after) : IpOwedKept clocks host after :=
  fun book here time => kept time book here time

end StackGlue.Poll
