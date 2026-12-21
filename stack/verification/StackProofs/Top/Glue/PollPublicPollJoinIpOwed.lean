import StackProofs.Top.Glue.PollPublicPollJoinIpBook
import StackProofs.Top.Glue.PollPublicPollJoinIpLogRead
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Lemmas.IpLessons

/-! The law of IP with the clause on its owed messages.

The native half of each call goes on with the book (`IpCallsKeep`), and the log half says which
owed messages the events of that same call send. Joined, every law of IP holds for the relation
that has the clause as well. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls IpLayerTop
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What the native calls named in IP's law do to the book. `Fit` is what an arrival asks of the
IP layer it comes to. -/
structure IpCallsKeep (R MB : Usize) (Fit : StackDriven.IpState R MB → Prop) : Prop where
  arrive : ∀ {now : U64} {ip after : StackDriven.IpState R MB} {below : _} {answer : _}, Fit ip →
    (ipTakes R MB).arrive ip now below = ok (answer, after) → IpCallKeeps (.arrive below answer) now ip after
  refused : ∀ {now : U64} {ip after : StackDriven.IpState R MB} {why : _},
    (ipTakes R MB).refused ip now why = ok after → IpCallKeeps (.refused why) now ip after
  release : ∀ {now : U64} {ip after : StackDriven.IpState R MB} {why : _},
    (ipTakes R MB).HoldsInst.release ip now why = ok after → IpCallKeeps (.release why) now ip after
  wrap : ∀ {now : U64} {ip after : StackDriven.IpState R MB} {request : _} {out written : Slice U8},
    ip.host.now.val ≤ callTime now →
    (ipTakes R MB).LayerInst.wrap ip now request out = ok (after, written) → IpCallKeeps (.wrap request out written) now ip after
  want : ∀ {now : U64} {ip after : StackDriven.IpState R MB} {request : _},
    (ipTakes R MB).LayerInst.want ip now request = ok after → IpCallKeeps (.want request) now ip after
  prepare : ∀ {now : U64} {ip after : StackDriven.IpState R MB} {offered : _},
    (ipTakes R MB).LayerInst.prepare ip now = ok (offered, after) → IpCallKeeps (.prepare offered) now ip after
  unsent : ∀ {now : U64} {ip after : StackDriven.IpState R MB} {why : _},
    (ipTakes R MB).LayerInst.unsent ip now why = ok after → IpCallKeeps (.unsent why) now ip after
  deferred : ∀ {now : U64} {ip after : StackDriven.IpState R MB},
    (ipTakes R MB).LayerInst.deferred ip now = ok after → IpCallKeeps .deferred now ip after
  unblocked : ∀ {now : U64} {ip after : StackDriven.IpState R MB},
    (ipTakes R MB).LayerInst.unblocked ip = ok after → IpCallKeeps .unblocked now ip after
  pathTooBig : ∀ {now : U64} {ip after : StackDriven.IpState R MB} {lesson : _},
    Ip.path_too_big (ipMem R MB) ip now lesson = ok after → IpCallKeeps (.pathTooBig lesson) now ip after
  /-- `emit` sends the oldest message, the one `front` offers. -/
  emit : ∀ {now : U64} {ip after : StackDriven.IpState R MB} {book : IpOwedBook}
    {offered : layer.Header (fictionet_interface_packets.Frame U32)} {out written : Slice U8}, book.At ip.host →
    icmp.Icmp.front (ipMem R MB) ip.host.icmp = ok (some offered) → out.length = offered.len.val →
    (ipTakes R MB).LayerInst.emit ip now out = ok (after, written) →
    ∃ entry rest next, book.pending = entry :: rest ∧ IpOwedCall ⟨.emit out written, now, ip, after⟩ book next ∧
      next.sent = book.sent ++ [(after.host.now.val, entry.frame)] ∧
      IpLayerWire.wire written.val = entry.frame.bytes ∧
      IpLayerWire.addrOf offered.requested.next_hop = entry.frame.nextHop ∧
      offered.requested.tos.val = entry.frame.tos

/-- The clause for IP's state and its whole log, going on from the point `before`. -/
def IpOwedAt (before : IpOwedPoint R MB) (ip : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) : Prop :=
  ∃ next : IpOwedPoint R MB, next.ip = ip ∧ IpOwedOutputs before next (ipOwedOutputs l)

variable {before : IpOwedPoint R MB} {now : U64} {ip after : StackDriven.IpState R MB} {l es : List IpNativeRoutedEv}
  {Fit : StackDriven.IpState R MB → Prop} {op : IpOp}

theorem IpOwedPoint.GoesOn.call {point : IpOwedPoint R MB} (goes : before.GoesOn point) {next : IpOwedBook}
    (one : IpOwedCall ⟨op, now, point.ip, after⟩ point.book next) : before.GoesOn ⟨after, next⟩ := by
  obtain ⟨_, run⟩ := goes
  exact ⟨_, run.trans (.call (call := ⟨op, now, point.ip, after⟩) one (.none _ _))⟩

/-- Events that send no owed message leave the clause. -/
theorem IpOwedAt.log (owed : IpOwedAt before ip l) (quiet : ipOwedOutputs es = []) : IpOwedAt before ip (l ++ es) := by
  obtain ⟨next, same, clause⟩ := owed
  exact ⟨next, same, clause.follows, clause.here, by rw [ipOwedOutputs_append, quiet, List.append_nil]; exact clause.sent⟩

/-- A native call that sends none goes on with the book. -/
theorem IpOwedAt.call (owed : IpOwedAt before ip l) (called : IpNativeCall op now ip after)
    (keeps : IpCallKeeps op now ip after) : IpOwedAt before after l := by
  obtain ⟨⟨_, book⟩, rfl, clause⟩ := owed
  obtain ⟨next, run, here, _, sent⟩ := keeps book clause.here (.inr (.inl rfl))
  exact ⟨⟨after, next⟩, rfl, clause.follows.call ⟨called, run, here⟩, here, sent.trans clause.sent⟩

/-- `emit` sends the message `front` offers, at the host's clock after the call. -/
theorem IpOwedAt.emit (calls : IpCallsKeep R MB Fit) (owed : IpOwedAt before ip l)
    {offered : layer.Header (fictionet_interface_packets.Frame U32)}
    {out written : Slice U8} (front : icmp.Icmp.front (ipMem R MB) ip.host.icmp = ok (some offered))
    (size : out.length = offered.len.val) (run : (ipTakes R MB).LayerInst.emit ip now out = ok (after, written))
    (logged : ipOwedOutputs es = [(after.host.now.val, ⟨RfcFormIpReading.ipAddrOf offered.requested.next_hop,
      RfcFormIpReading.ipWire written.val, offered.requested.tos.val⟩)]) : IpOwedAt before after (l ++ es) := by
  obtain ⟨⟨_, book⟩, rfl, clause⟩ := owed
  obtain ⟨entry, _, next, _, called, sent, octets, hop, tos⟩ := calls.emit clause.here front size run
  refine ⟨⟨after, next⟩, rfl, clause.follows.call called, called.here, ?_⟩
  rw [ipOwedOutputs_append, logged, ← clause.sent]
  refine sent.trans ?_
  have same : entry.frame = ⟨entry.frame.nextHop, entry.frame.bytes, entry.frame.tos⟩ := rfl
  rw [same, ← hop, ← octets, ← tos]
  rfl

section Rel

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
  {ctor : Whole.State → Prop}

/-- IP at its history, with the clause on its owed messages. -/
def IpOwedRel (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : Whole.Six)
    (ctor : Whole.State → Prop) (before : IpOwedPoint R MB) (ip : StackDriven.IpState R MB)
    (l : List IpNativeRoutedEv) (h : List IpEv) : Prop :=
  IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h ∧ IpOwedAt before ip l

local notation "Base" => IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
local notation "Both" => IpOwedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor before
local notation "Rfc" => ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀

variable {h more : List IpEv}

/-- Events between two points of IP's history that hand no unit down send no owed message. -/
theorem ipOwed_quiet {first last : StackDriven.IpState R MB} (here : Base first l h)
    (there : Base last (l ++ es) (h ++ more)) (quiet : (downs more).filterMap ipUnitFrame = []) :
    ipOwedOutputs es = [] :=
  (IpLogShows.of_kept here.kept there.kept).no_unit quiet

/-- A native call that hands no unit down. -/
theorem IpOwedRel.call (here : Both ip l h) (called : IpNativeCall op now ip after) (keeps : IpCallKeeps op now ip after)
    (last : Base after (l ++ es) (h ++ more)) (quiet : (downs more).filterMap ipUnitFrame = []) :
    Both after (l ++ es) (h ++ more) :=
  ⟨last, (here.2.call called keeps).log (ipOwed_quiet here.1 last quiet)⟩

/-- The same where nothing crossed. -/
theorem IpOwedRel.silent (here : Both ip l h) (called : IpNativeCall op now ip after) (keeps : IpCallKeeps op now ip after)
    (last : Base after (l ++ es) h) : Both after (l ++ es) h := by
  have whole := here.call (more := []) called keeps (by rwa [List.append_nil h]) rfl
  rwa [List.append_nil h] at whole

/-- A datagram of the layer above goes out: the one unit handed down is its own. -/
theorem IpOwedRel.wrapped (calls : IpCallsKeep R MB Fit) (here : Both ip l h) (late : ip.host.now.val ≤ callTime now)
    {request : _} {out written : Slice U8} {payload octets : List U8} {below : fictionet_interface_packets.Frame U32}
    (run : (ipTakes R MB).LayerInst.wrap ip now request out = ok (after, written))
    (last : Base after (l ++ es) (h ++ [.above (.unit request payload), .down (.unit below octets)])) :
    Both after (l ++ es) (h ++ [.above (.unit request payload), .down (.unit below octets)]) :=
  ⟨last, (here.2.call (.wrap run) (calls.wrap late run)).log (IpLogShows.of_kept here.1.kept last.kept).send⟩

/-- The clock of the events of `emit` is the one the host has after its tick. -/
theorem ip_emit_clock (here : Base ip l h) {out written : Slice U8}
    (run : (ipTakes R MB).LayerInst.emit ip now out = ok (after, written)) : after.host.now.val = (Rfc).clock l now := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := here
  have same := atSt.now_eq
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) ip now out = _ at run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at run
  obtain ⟨⟨_, moved⟩, ticked, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  rw [← (Library.ok_pair_inj run).1]
  change moved.now.val = max (callTime now) ((Rfc).latest l)
  rw [← same]
  unfold Host.tick at ticked
  rw [Machines.call_time_eq, Std.bind_ok] at ticked
  have cut : (Machines.callNow now).val = callTime now := Machines.callNow_val now
  split at ticked
  · rename_i later
    rw [← (Library.ok_pair_inj ticked).2]
    have later : ip.host.now.val < (Machines.callNow now).val := later
    change (Machines.callNow now).val = _
    omega
  · rename_i early
    rw [← (Library.ok_pair_inj ticked).2]
    have early : ¬ ip.host.now.val < (Machines.callNow now).val := early
    omega

/-- The oldest owed message goes out. -/
theorem IpOwedRel.emitted (calls : IpCallsKeep R MB Fit) (here : Both ip l h)
    {offered : layer.Header (fictionet_interface_packets.Frame U32)} {out written : Slice U8}
    (front : icmp.Icmp.front (ipMem R MB) ip.host.icmp = ok (some offered)) (size : out.length = offered.len.val)
    (run : (ipTakes R MB).LayerInst.emit ip now out = ok (after, written))
    (last : Base after (l ++ es) (h ++ [.down (.unit offered.requested written.val)]))
    (at_ : (Rfc).At ((Rfc).clock l now) es) :
    Both after (l ++ es) (h ++ [.down (.unit offered.requested written.val)]) := by
  refine ⟨last, here.2.emit calls front size run ?_⟩
  rw [(IpLogShows.of_kept here.1.kept last.kept).no_send at_ (by simp), ip_emit_clock here.1 run]
  rfl

/-- A datagram IP held is let go: the events of the arrival are those up to here. -/
theorem IpOwedRel.released {held : StackDriven.IpState R MB} {first rest : List IpNativeRoutedEv} {taken : List IpEv}
    (here : Both ip l h) (owed : IpOwedAt before held l) (called : IpNativeCall op now held after)
    (keeps : IpCallKeeps op now held after) (last : Base after (l ++ first ++ rest) (h ++ taken ++ more))
    (quiet : (downs (taken ++ more)).filterMap ipUnitFrame = []) : Both after (l ++ first ++ rest) (h ++ taken ++ more) := by
  rw [List.append_assoc, List.append_assoc] at last ⊢
  exact ⟨last, (owed.call called keeps).log (ipOwed_quiet here.1 last quiet)⟩

/-- **IP's law with the clause on its owed messages**, from its law without it and the book
over its native calls. -/
theorem ipOwed_admittedClockSpec {deviceMtu : U32} (mtu : c₀.mtu.val = deviceMtu.val) (calls : IpCallsKeep R MB Fit)
    (fit : ∀ {ip : StackDriven.IpState R MB} {l h}, Base ip l h → Fit ip) (before : IpOwedPoint R MB) :
    IpAdmittedClockSpec R MB (Rfc) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpOwedRel c₀ e4₀ g4 g6 six₀ ctor before)
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true
      (some (linkSixNoticeMtuOk deviceMtu)) (some (fun s => Last6Fresh (liveRoutes6 s) s)) := by
  have base := ipNativeUnifiedRel_admittedClockSpec (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor deviceMtu mtu
  refine ⟨fun rel => rel.1.kept, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun rel => base.wake rel.1⟩
  · intro s l h now b rel clock evidence
    obtain ⟨a, s', run, hands, rest⟩ := base.arriveAt now b rel.1 clock evidence
    have called := IpNativeCall.arrive run
    have keeps := calls.arrive (fit rel.1) run
    have quiet : (downs (.below b :: answer a : List IpEv)).filterMap ipUnitFrame = [] := by cases a <;> rfl
    refine ⟨a, s', run, hands, ?_⟩
    rcases rest with ⟨es, up, at_, time, held, refused⟩ | ⟨done, owes, es, control, next, more⟩
    · refine .inl ⟨es, fun other => rel.call called keeps (up other) quiet, at_, time, fun is => ?_, ?_⟩
      · have owed := rel.2.call called keeps
        obtain ⟨⟨s₁, es₁, run₁, next₁, more₁⟩, record, has, each⟩ := held is
        refine ⟨⟨s₁, es₁, run₁, rel.released owed (.release run₁) (calls.release run₁) next₁ rfl, more₁⟩,
          record, has, fun x here => ?_⟩
        obtain ⟨⟨s₂, es₂, run₂, next₂, more₂⟩, refusals⟩ := each x here
        refine ⟨⟨s₂, es₂, run₂, rel.released owed (.release run₂) (calls.release run₂) next₂ rfl, more₂⟩,
          fun why back => ?_⟩
        obtain ⟨k, hold, s₃, es₃, run₃, next₃, more₃⟩ := refusals why back
        exact ⟨k, hold, s₃, es₃, run₃, rel.released owed (.release run₃) (calls.release run₃) next₃ rfl, more₃⟩
      · intro x is why back
        obtain ⟨s'', es', run', next, more⟩ := refused x is why back
        have first := rel.call called keeps (up (by rw [is]; exact fun no => by cases no)) quiet
        exact ⟨s'', es', run', first.call (.refused run') (calls.refused run') next rfl, more⟩
    · exact .inr ⟨done, owes, es, control, rel.call called keeps next rfl, more⟩
  · intro s l h now q admitted rel
    obtain ⟨x, s', es, run, next, more⟩ := base.call now q admitted rel.1
    refine ⟨x, s', es, run, ?_, more⟩
    cases q with
    | maxSizes asked =>
      obtain ⟨_, _, same⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same
      exact ⟨next, rel.2.log (ipOwed_quiet rel.1 next rfl)⟩
    | pathTooBig lesson =>
      obtain ⟨_, told, same⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same
      exact rel.call (.pathTooBig told) (calls.pathTooBig told) next rfl
    | acquiring _ | loopback _ | reassemblyTimeout _ => exact admitted.elim
  · intro s l h now rel
    obtain ⟨p, s', es, run, next, at_, time, _⟩ := base.pull now rel.1
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((IpLayerSend.pull_spec (ipMem R MB) s now).symm.trans run)
    exact ⟨_, _, es, run, ⟨next, rel.2.log (ipOwed_quiet rel.1 next rfl)⟩, at_, time, fun _ no => by cases no⟩
  · intro s l h rq rel
    obtain ⟨o, prepared, run, _, again, bounded⟩ := base.headerDecision rq rel.1
    obtain rfl := ip_header_keeps_ip run
    exact ⟨o, _, run, rel, again, bounded⟩
  · intro s l h rq rel
    refine IpHeaderGuard.map ?_ (base.header rq rel.1)
    rintro ⟨o, prepared, run, _, again, ready, later, never⟩
    obtain rfl := ip_header_keeps_ip run
    refine ⟨o, _, run, rel, again, fun hd is => ?_, later, fun f is now => ?_⟩
    · obtain ⟨length, least, wraps, refusals⟩ := ready hd is
      refine ⟨length, least, fun now late out fits sized => ?_, fun f selected => ?_⟩
      · obtain ⟨s', out', es, run', size, kept, down, next, more⟩ := wraps now late out fits sized
        exact ⟨s', out', es, run', size, kept, down, rel.wrapped calls late run' next, more⟩
      · obtain ⟨g, answer, each⟩ := refusals f selected
        refine ⟨g, answer, fun now => ?_⟩
        obtain ⟨es, next, more⟩ := each now
        exact ⟨es, ⟨next, rel.2.log (ipOwed_quiet rel.1 next rfl)⟩, more⟩
    · obtain ⟨es, next, more⟩ := never f is now
      exact ⟨es, ⟨next, rel.2.log (ipOwed_quiet rel.1 next rfl)⟩, more⟩
  · intro s l h now rq rel
    obtain ⟨s', es, run, next, more⟩ := base.want now rq rel.1
    exact ⟨s', es, run, rel.silent (.want run) (calls.want run) next, more⟩
  · intro s l h now rel clock
    obtain ⟨o, s', es, run, next, at_, some_, none_⟩ := base.prepareAt now rel.1 clock
    have first := rel.silent (.prepare run) (calls.prepare run) next
    refine ⟨o, s', es, run, first, at_, fun hd is => ?_, none_⟩
    subst is
    obtain ⟨length, sized, time, emits, unsents, s₁, es₁, run₁, ⟨next₁, defers⟩, more₁⟩ := some_ hd rfl
    refine ⟨length, sized, time, fun out fits => ?_, fun f => ?_, s₁, es₁, run₁,
      ⟨first.call (.deferred run₁) (calls.deferred run₁) next₁ rfl, defers⟩, more₁⟩
    · obtain ⟨s'', out', es', run', size, next', at', time'⟩ := emits out fits
      exact ⟨s'', out', es', run', size, first.emitted calls (ip_prepare_some_front run) fits run' next' at', at', time'⟩
    · obtain ⟨s'', es', run', next', more⟩ := unsents f
      exact ⟨s'', es', run', first.call (.unsent run') (calls.unsent run') next' rfl, more⟩
  · intro s l h rel
    obtain ⟨s', run, next⟩ := base.unblocked rel.1
    exact ⟨s', run, next, rel.2.call (now := 0#u64) (.unblocked run) (calls.unblocked run)⟩

#print axioms ipOwed_admittedClockSpec

end Rel

end StackGlue.Poll
