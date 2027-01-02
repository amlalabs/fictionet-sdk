import IpLayer.Top.Inside.Answered
import IpLayer.Top.Inside.FirstUnreachable
import IpLayer.Top.Inside.OwedAway
import IpLayer.Top.Inside.Scratch
import IpLayer.Top.Inside.Turn
import IpLayer.Top.Inside.Sender
import IpLayer.Top.Runs.Answered4
import StackProofs.Effect.Tx.EmitLocal
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Control.BackInside
import StackProofs.Top.Control.CameInside
import StackProofs.Top.Glue.FirstOwedInside
import StackProofs.Top.Glue.PollNativeUnifiedIpClose
import StackProofs.Top.Glue.PollPublicPollJoinIpLogRead

/-! # A packet that stays inside the host goes on IP's record

A message that IP owes the host itself leaves and arrives at once: two events of the record, both inside the host. The link sees
none of it, and what the arrival hands up is what the call answers. When a transport hands that back, it is a third event. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerHost IpLayerTop
open IpLayerV4 (castOf)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem WroteScratch)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState} {now : U64}
  {was : StackAccept.Turning} {but : List UInt8 → Prop}

/-- What the event hands up is what the call answers. -/
theorem came_up {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {hosted : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {came : Whole.Below} {a : ArrivalAnswer}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ev : Whole.Ev} {taken : TakenAddress}
    (inside : CameInside mem c₀ hosted s st now came a host ev taken) :
    List.Forall₂ RfcFormIpReading.ipReading.up (ups (answer a : List IpEv)) (ipEvolvedUp c₀ (.normal ev)) := by
  rcases inside.up with ⟨rfl, up⟩ | ⟨u, u', rfl, up, read⟩ <;> rw [up]
  · exact .nil
  · exact .cons (read.elim (readUp4_to_reading u u') (readUp6_to_reading u u')) .nil

/-- `es` came on IP's record after `l` in calls at `now`: they are quiet, `l₀` being the record before the quiet events, and miss no
deadline. No message owed went to the link. -/
structure CameOn (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix)
    (l₀ l es : List IpNativeRoutedEv) (now : U64) : Prop where
  tail : EventTailFrom (IpEvQuiet True) l₀ (l ++ es)
  timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At now.val es
  onTime : OnTime (ipOwnClockRfc c₀ e4₀ g4 g6 six₀) l es now.val now.val
  silent : ipOffTurn es = []

/-- A step inside the host is at its time. -/
theorem at_inHost {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {t : Nat} {ev : Whole.Ev}
    {address : TakenAddress} : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t [.inHost t ev address] := fun _ member _ when => by
  rw [List.mem_singleton.mp member] at when; exact (Option.some.inj when).symm

theorem CameOn.append {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l₀ l es more : List IpNativeRoutedEv} {now : U64} (first : CameOn c₀ e4₀ g4 g6 six₀ l₀ l es now)
    (next : CameOn c₀ e4₀ g4 g6 six₀ l₀ (l ++ es) more now) : CameOn c₀ e4₀ g4 g6 six₀ l₀ l (es ++ more) now where
  tail := by rw [← List.append_assoc]; exact next.tail
  timed := at_append first.timed next.timed
  onTime left := by rw [← List.append_assoc]; exact next.onTime (first.onTime left)
  silent := by rw [ipOffTurn_append, first.silent, next.silent, List.append_nil]

/-- What a call at `now` did is on the record, `h` being the calls with it: IP is then `s'`, and `q` in the state of the rules,
which had `l` as its events before, and `l₀` before the quiet ones. No message owed went to the link. `was` is where a datagram
inside the host then is on its way, and `but` the messages owed that are not read for their next hop. -/
def OnRecordAt (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (l₀ l : List IpNativeRoutedEv) (st : IpEvolvedState) (now : U64) (s' : StackDriven.IpState im) (h : List IpEv)
    (q : Whole.State) (was : StackAccept.Turning := .none) (but : List UInt8 → Prop := fun _ => False) : Prop :=
  s'.host.now = now ∧ q.six = st.q.six ∧ ∃ es, IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) h
    { st with q } was but ∧ CameOn c₀ e4₀ g4 g6 six₀ l₀ l es now

/-- What arrived is no longer on its way. -/
theorem arrivedBy_free {t t' : Nat} {ev : Whole.Ev} {f : StackBoundary.Frame} {rest : List StackBoundary.Frame} :
    StackAccept.arrivedBy t ev ≠ .sent t' f rest := by
  unfold StackAccept.arrivedBy
  split <;> nofun

/-- An event of the clock's own after two inside the host sends no message to the link. -/
private theorem ipOffTurn_between (c₀ : Config) {t t₁ t₂ : Nat} {ev₁ ev₂ : Whole.Ev} {a₁ a₂ : TakenAddress} {e : IpNativeRoutedEv}
    (between : Between t e) : ipOffTurn ([.inHost t₁ ev₁ a₁, .inHost t₂ ev₂ a₂] ++ [e]) = [] :=
  List.filter_eq_nil_iff.mpr fun x member => Bool.eq_false_iff.mp <| by
    rcases List.mem_append.mp member with inside | last
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl <;> rfl
    · rw [List.mem_singleton.mp last]
      have shows := between.shows (c₀ := c₀)
      exact offTurn_of_silent (shows.down e (.head _)) (by rw [shows.above e (.head _)]; nofun)

/-- A call that leaves the settings and the neighbors leaves what is for the host itself. -/
theorem IpNativeUnifiedAt.same_self {q : Whole.State} {s' : StackDriven.IpState im} {l' h' was' but'}
    (before : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
    (after : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' l' h' { st with q } was' but') (table : q.six = st.q.six)
    {t : Nat} {address : List UInt8} : ({ st with q } : IpEvolvedState).ToSelf c₀ t address ↔ st.ToSelf c₀ t address := by
  have same : ({ st with q } : IpEvolvedState).hostConfig c₀ = st.hostConfig c₀ := after.hostConfig_eq.trans
      before.hostConfig_eq.symm
  unfold IpEvolvedState.ToSelf
  rw [same]
  simp only [IpEvolvedState.takes4, IpEvolvedState.takes6, table]

/-- **A message owed that is for the host itself leaves and arrives, and both go on the record.** -/
theorem IpNativeUnifiedAt.owed_inside
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st .none but) (quiet : EventTailFrom (IpEvQuiet True) l₀ l)
    (within : callNow now = now) (here : s.host.now = now) {place : Usize} {f : StackBoundary.Frame} {out : Slice U8}
    (message : MessageAt (ipMem im) s.host.icmp place.val f false)
    (before : ∀ i < place.val, ∀ g, MessageAt (ipMem im) s.host.icmp i g false → ¬ st.ToSelf c₀ now.val (frameKey g).destination)
    (self : st.ToSelf c₀ now.val (frameKey f).destination) (length : out.length = f.bytes.length) :
    ∃ gone packet a host q, Host.emit_icmp_at (ipMem im) s.host now place out = ok (gone, packet) ∧
      Host.arrive_local (ipMem im) gone now packet = ok (a, host) ∧ host.icmp.len.val + 1 = s.host.icmp.len.val ∧
      IpLayerQueue.framesOwed (ipMem im) host.icmp < IpLayerQueue.framesOwed (ipMem im) s.host.icmp ∧
      OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l st now { s with host } (h ++ answer a) q .none but ∧
      IpLayerTop.BringsError a ∧ routing host = routing s.host ∧
      owedAway c₀ { st with q } now.val = owedAway c₀ st now.val := by
  rw [← within] at before self
  obtain ⟨gone, packet, a, host, left, emitted, run, without, one, fewer, ⟨routed, clock, settled, limit4⟩, brings, taken, sent4,
    sent6, ev, address, goes, ids, arrives⟩ :=
      atSt.routedAt.owed_inside StackDriven.ipMem_laws (by rw [here, within]) message before self length
  rw [within] at clock
  replace clock : host.now = now := UScalar.eq_of_val_eq (Nat.le_antisymm clock.2 clock.1)
  have judged : Rfc.Runs (· = st) (JudgedStep c₀) _ _ := .snoc (log := [_])
    (.snoc (log := []) (.nil rfl) (judgedStep_plain goes fun _ is_ => by cases is_; rfl)) arrives.judged
  have untold : ipEvolvedAbove c₀ (.normal ev) = [] := by
    obtain ⟨_, _, move, -⟩ := arrives.step.inside
    exact above_of_below move.about arrives.below
  have moves : (IpNativeRoutedEv.inHost (callNow now).val ev address).refusedInside = false := arrives.accepted
  have stamped : ∀ e ∈ [IpNativeRoutedEv.inHost (callNow now).val
        (.out (callNow now).val { f with nextHop := (frameKey f).destination }) taken, .inHost (callNow now).val ev address],
      ipNativeRoutedTime c₀ e = some now.val := by
    rw [within]; simp [ipNativeRoutedTime]
  have timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At now.val _ := fun e inside t when => Option.some.inj
      ((stamped e inside).symm.trans when) |>.symm
  have crossed := (atSt.control.crossed.next (e := .inHost (callNow now).val (.out (callNow now).val _) taken)
    (.sent (f := { f with nextHop := (frameKey f).destination }) (rest := []) nofun rfl)
        (by rintro - ⟨_, _, no⟩; cases no)
      (sends := by rintro _ _ _ _ ⟨⟩ ⟨⟩; exact ⟨without.plain (st.hostConfig c₀),
        without.unreachable (ipNativeRoutedRuns_unreachable atSt.runsInit)⟩)).next
    (.arrives (taken := address) arrives.below) (fun _ took => by
      cases six : (frameKey f).ipv6 with
      | true => exact atSt.mtu_eq_base ▸ atSt.routedAt.frame6_mtu self six
      | false =>
        obtain ⟨_, _, took⟩ := took
        have came := arrives.below.symm.trans took
        simp [cameBack, six] at came) (fun _ => show Plain4 (ipEvolvedBelow c₀ (.normal ev)) from arrives.below ▸ arrives.plain)
    arrives.whole (sendsPlain_of_below arrives.below)
  rw [List.append_assoc] at crossed
  obtain ⟨age, q, between, owed, record, table, tail, timed, onTime⟩ := atSt.close_aged (s' := { s with host }) (xs := answer a)
      quiet
    crossed (fun _ _ _ => arrivedBy_free)
    (atSt.control.own.still (owed := without.subset) (front := without.front.trans))
        (.snoc (.one goes ids) arrives.step arrives.ids) judged
    { below := by rcases arrives.up with ⟨rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> rfl
      above := by
        rcases arrives.up with ⟨rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp [ipNativeRoutedAbove, untold, tookAbove, answer] <;> rfl
      up := by rw [List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton]; exact came_up arrives.toCameInside
      down := by rcases arrives.up with ⟨rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> exact .nil
      quiet := by simpa [IpEvQuiet] using moves
      quiet4 := rfl
      crosses := crosses_answer arrives.named }
    arrives.left rfl ⟨.of (keeps_settled StackDriven.ipMem_laws settled), settled.groupsRead⟩ limit4 (redirOf_of_routing routed) rfl
    (by rw [here]) timed (by rw [clock])
    fun plain _ => by
      have old := atSt.defaultHops fun ev inside => plain ev (List.mem_append_left _ inside)
      exact ⟨old.stored, ⟨old.routes.gateway, old.routes.learned⟩, old.hops.left .of_q fun _ inside _ => without.behind inside⟩
  exact ⟨gone, packet, a, host, q, emitted, run, one, fewer, ⟨clock, table, _, record, tail, timed, onTime, ipOffTurn_between c₀
      between⟩, brings, routed,
    owedAway_taken (atSt.same_self record table) (owed ▸ without) (within ▸ self)⟩

/-- An event with a rule of the host's own that sends nothing keeps what is known of the next hops. -/
private theorem IpNativeUnifiedAt.hops_ruled
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) {e : IpNativeRoutedEv} {st' : IpEvolvedState}
    (judged : JudgedStep c₀ st e st') (ruled : HostRuled e) (exempt : Exempt but e) :
    (∀ x ∈ l ++ [e], TakesNoRedirect c₀ x) → (∀ x ∈ [e], FitsClock c₀ x) → DefaultHops4 c₀ (l ++ [e]) st' but :=
  fun plain fits => JudgedStep.hops4 (.snoc (log := []) (.nil rfl) judged)
    (fun x member => by rw [List.mem_singleton.mp member]; exact ruled)
    (fun x member => by rw [List.mem_singleton.mp member]; exact exempt)
    (fun x member => plain x (List.mem_append_right _ member)) fits
    (atSt.defaultHops fun x member => plain x (List.mem_append_left _ member))

/-- A datagram handed back inside the host is one event of the record, when no message owed had to go for the error. -/
private theorem IpNativeUnifiedAt.record_back
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (quiet : EventTailFrom (IpEvQuiet True) l₀ l)
    (here : s.host.now = now) {ev : Whole.Ev} {taken : TakenAddress} {host : StackDifftest.StackHost im}
    {owed drops : List StackBoundary.Frame} {errors6 : List Nat} {refused : List Machines.Storage.Refusal} {why}
    (inside : RefusedInside (ipMem im) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ s st now ev taken host st.q.owed drops
      { st with q := { st.q with owed, errors6, refused } })
    (judged : JudgedStep c₀ st (.inHost now.val ev taken) { st with q := { st.q with owed, errors6, refused } })
    (kept : SameHeld s { s with host } ∧ host.limit4 = s.host.limit4) (ruled : ¬ sendsOrRoutes ev)
    (front : st.q.owed.takeWhile laterFragment = [] → owed.takeWhile laterFragment = [])
    (moves : (IpNativeRoutedEv.inHost now.val ev taken).refusedInside = false) (exempt : Exempt but (.inHost now.val ev taken))
    (tells : Tells c₀ h [.above (.refusal why)] [.inHost now.val ev taken])
    (crossed : Crossed c₀ (l ++ [.inHost now.val ev taken])) :
    OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l st now { s with host } (h ++ [.above (.refusal why)])
      { st.q with owed, errors6, refused } .none but := by
  obtain ⟨record, tail, onTime⟩ := atSt.on_record (s' := { s with host }) (es := [.inHost now.val ev taken]) quiet crossed
    (atSt.control.own.next judged.1 rfl (exempt rfl) front) (.one inside.step inside.ids) (.snoc (log := []) (.nil rfl) judged)
    { tells with quiet := List.forall_mem_singleton.mpr (ipEvQuiet_of_preservesSix trivial moves fun _ => trivial), quiet4 := rfl, crosses := by simp }
    inside.at_ rfl kept.1 kept.2 inside.redirect rfl
    (by rw [IpLayerTop.latest_append, ← atSt.now_eq, here, inside.clock, latest_singleton_some _ _ _ (ipMovesTo_outside moves), Nat.max_self])
    (by rw [inside.clock, ← here]; exact atSt.aged) at_inHost
    (atSt.hops_ruled judged (.inl ⟨_, rfl, ruled⟩) exempt)
  exact ⟨inside.clock, rfl, _, record, tail, at_inHost, onTime, rfl⟩

/-- So is one whose error the memory refused, though it was due. -/
private theorem IpNativeUnifiedAt.record_lost {p : List UInt8}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st (.up now.val p) but)
    (quiet : EventTailFrom (IpEvQuiet True) l₀ l) (here : s.host.now = now) {lacks : HandBack} {no : Machines.Storage.Refusal} {taken : TakenAddress}
    {host : StackDifftest.StackHost im} {drops : List StackBoundary.Frame} {why}
    (inside : RefusedInside (ipMem im) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ s st now
      (.refused (.handedBack now.val p .unicast lacks) no) taken host st.q.owed drops
      { st with q := { st.q with refused := st.q.refused ++ [no] } })
    (kept : SameHeld s { s with host }) (still : host.limit4 = s.host.limit4)
    (due : StackAccept.LossDue c₀ (fun _ _ => insideHost (hostConfigTaking (st.hostConfig c₀) taken)) (insideHost (st.hostConfig c₀)) st
      (.handedBack now.val p .unicast lacks))
    (tells : [.handBack p .unicast lacks] = tookAbove RfcFormIpReading.ipReading h [.above (.refusal why)]) :
    OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l st now { s with host } (h ++ [.above (.refusal why)])
      { st.q with refused := st.q.refused ++ [no] } .none but :=
  atSt.record_back quiet here inside (judged_lost_inside inside.step rfl due) ⟨kept, still⟩ id id rfl (fun _ _ made => nomatch made)
    ⟨rfl, tells, .nil, .nil⟩ (atSt.control.crossed.next (.handedBack rfl) (by rintro - ⟨_, _, no⟩; cases no))

/-- **What a packet inside the host brought a transport is handed back**, and that goes on the record. The queue of the messages
owed has a place free or its first message fits (`RoomOrFits`), so that none has to go for the error. An ICMP error handed back
changes nothing. -/
theorem IpNativeUnifiedAt.back_inside
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (quiet : EventTailFrom (IpEvQuiet True) l₀ l)
    (within : callNow now = now) (here : s.host.now = now) {record}
    (handed : ∀ {protocol d}, record = .Transport protocol d →
      was = .up now.val (wire d.packet.val) ∧ RoomOrFits (ipMem im) s.host st.q.owed ∧
        ∃ came, HandedInside c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ st now d came)
    (free : ∀ now f rest, was ≠ .sent now f rest)
    (aims : ∀ b, st.ToSelf c₀ now.val (aimOf b) → but b) {why} (back : RfcFormIpReading.ipBackUp why (.Upward record)) :
    ∃ host q, Host.refused_local (ipMem im) s.host now why = ok host ∧
      OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l st now { s with host } (h ++ [.above (.refusal why)]) q .none but ∧
      OwedInside c₀ st { st with q } now.val ∧
      ((∃ protocol e, record = .Error protocol e) → host = s.host ∧ q = st.q) := by
  have datagram {protocol d which} (is_ : record = .Transport protocol d) (names : refusal_of why = ok (some (d, which)))
      (tells : tookAbove RfcFormIpReading.ipReading h [.above (.refusal why)] =
        [.handBack (wire d.packet.val) (castOf d.link) (handBackOf which)]) :
      ∃ host q, Host.refused_local (ipMem im) s.host now why = ok host ∧
        OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l st now { s with host } (h ++ [.above (.refusal why)]) q .none but ∧
        OwedInside c₀ st { st with q } now.val ∧
        ((∃ protocol e, record = .Error protocol e) → host = s.host ∧ q = st.q) := by
    obtain ⟨rfl, fits, came, handed⟩ := handed is_
    have fits : RoomOrFits (ipMem im) { s.host with now } st.q.owed := by subst here; exact fits
    have forward : s.host.now.val ≤ (callNow now).val := by rw [here, within]
    rw [handed.alone] at tells
    have untrue : ∀ {P : Prop}, (∃ protocol e, record = .Error protocol e) → P := by rintro _ ⟨_, _, no⟩; cases is_.symm.trans no
    have limits {host} (run : Host.refused_local (ipMem im) s.host now why = ok host) : SameHeld s { s with host } :=
      ⟨.of (local_reads StackDriven.ipMem_laws (.refuses run)), local_groups (.refuses run)⟩
    cases handed with
    | four alone cut answers self from_ =>
      obtain ⟨host, left, drops, run, sent⟩ :=
        atSt.routedAt.refused_inside4 forward names (by rw [within]; exact .four alone cut answers self from_)
      rw [within] at sent
      obtain ⟨owe, inside, alone_, message⟩ | ⟨no, inside, still, due⟩ := sent
      swap
      · obtain rfl := inside.stays fits
        refine ⟨host, _, run, atSt.record_lost quiet here inside (limits run) still ?_ tells.symm,
          ⟨rfl, inside.free⟩, untrue⟩
        dsimp only [StackAccept.LossDue]
        rw [ite_eq_right (by have := answers.well_formed.2.1; unfold StackAccept.version; omega), atSt.hostConfig_eq]
        rintro at_ same quiet
        have none_ := noErrorBack4_of_quiet (own := true) quiet
        rw [atSt.routes4Eq, atSt.routes6Eq] at none_
        exact due (same ▸ none_)
      obtain rfl := inside.stays fits
      have mtu : 34 ≤ c₀.mtu.val := atSt.mtu_eq_base ▸ (by decide : 34 ≤ 68).trans (nativeConfigOk_mtu4_ge_68 atSt.inv.cfgOk).1
      have returns {f} (made : f ∈ owe) : st.ToSelf c₀ now.val (aimOf f.bytes) := by
        rw [aimOf_four (message.routed f made).1, (ipNativeRoutedStep_reports4 inside.step mtu made).2.1]; exact from_
      refine ⟨host, _, run, atSt.record_back quiet here inside (judged_handBack4_inside (limit' := host.limit4) inside.step ?_ ?_
        (atSt.errors.kept ?_) alone_) ⟨limits run, message.still rfl⟩ id
        (front_append inside.step.back4.2).1.trans rfl
        (fun _ _ made => aims _ (returns made)) ⟨rfl, tells.symm, .nil, .nil⟩
        (atSt.control.crossed.next (.handedBack rfl) (by rintro - ⟨_, _, no⟩; cases no)),
        ⟨owedAway_grows .rfl inside.step.back4.2 inside.step.back4.1 fun _ => returns, inside.free⟩, untrue⟩
      · rw [atSt.hostConfig_eq, atSt.routes4Eq, atSt.routes6Eq]; exact message
      · rw [atSt.hostConfig_eq]; exact answers
      · rw [← atSt.now_eq, here]
    | six alone cut accepted other self from_ =>
      have version := accepted.1.2.1
      obtain ⟨host, left, drops, run, limit4, sent⟩ :=
        atSt.routedAt.refused_inside6 forward names (by rw [within]; exact .six alone cut accepted other self from_)
      rw [within] at sent
      obtain ⟨owe, errors6, inside, goes, silent⟩ | ⟨no, inside, due⟩ := sent
      swap
      · obtain rfl := inside.stays fits
        refine ⟨host, _, run, atSt.record_lost quiet here inside (limits run) limit4 ?_ tells.symm,
          ⟨rfl, inside.free⟩, untrue⟩
        dsimp only [StackAccept.LossDue]
        rw [ite_eq_left (show StackAccept.version _ = 6 from version), atSt.hostConfig_eq]
        exact mt quietError6_reasons.mpr (by rw [atSt.routes4Eq, atSt.routes6Eq]; exact due)
      obtain rfl := inside.stays fits
      refine ⟨host, _, run, atSt.record_back quiet here inside (judged_handBack6_inside version inside.step rfl ?_ ?_)
        ⟨limits run, limit4⟩ id (front_append inside.step.back6.2).1.trans rfl (fun _ f made => aims _ (by
          rw [aimOf_returned6 inside.step made]; exact from_)) ⟨rfl, tells.symm, .nil, .nil⟩
        (atSt.control.crossed.next (.handedBack rfl) (by rintro - ⟨_, _, no⟩; cases no)),
        ⟨owedAway_grows .rfl inside.step.back6.2 inside.step.back6.1 fun f made => by rw [aimOf_returned6 inside.step made]; exact from_,
          inside.free⟩, untrue⟩
      · rw [atSt.hostConfig_eq, atSt.routes4Eq, atSt.routes6Eq]; exact goes
      · rw [atSt.hostConfig_eq, atSt.routes4Eq, atSt.routes6Eq]; exact silent
  rcases back with rfl | ⟨protocol, d, is_, rfl⟩
  swap
  · cases is_
    exact datagram rfl rfl (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev, handBackOf])
  cases record with
  | Transport protocol d =>
    exact datagram rfl rfl (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev, handBackOf])
  | Error protocol e =>
    let ev : IpNativeRoutedEv := .evolved (.normal (.errorBack protocol.val (RfcFormIpReading.ipErrorOf e)))
    have judged : JudgedStep c₀ st ev st :=
      judgedStep_plain ⟨.normal id _ id rfl, IpEvolvedEv.noEnd4 rfl⟩ (by rintro _ ⟨⟩; rfl)
    have timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At now.val [ev] := fun x member t when => by
      rw [List.mem_singleton.mp member] at when; cases when
    obtain ⟨record, tail, onTime⟩ := atSt.on_record (s' := s) (es := [ev]) (q' := st.q)
      (xs := [.above (.refusal (.Neither (.Upward (.Error protocol e))))]) quiet
      (atSt.control.crossed.next (e := ev) (.other free (by simp [ev])
        (by simp [ev, ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Rfc.ofSteps]) (by simp [ev, StackAccept.wholeEvent, StackAccept.completes]))
        (by simp [ev, StackAccept.insideOnly]) (sends := sendsPlain_of_outside rfl)) atSt.control.own.still
      (.one judged.1 (.still rfl)) (.snoc (log := []) (.nil rfl) judged)
      { below := rfl
        above := by simp [ev, ipNativeRoutedAbove, ipEvolvedAbove, tookAbove, RfcFormIpReading.ipReading, Whole.whole, Rfc.ofSteps]
        up := .nil, down := .nil, quiet := by simp [ev, IpEvQuiet, IpNativeRoutedEv.refusedInside], quiet4 := rfl, crosses := by simp }
      atSt.routedAt rfl (.refl s) rfl rfl rfl
      (by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]; exact atSt.now_eq) atSt.aged timed
      (atSt.hops_ruled judged (.inl ⟨_, rfl, id⟩) fun no => by cases no)
    exact ⟨s.host, st.q, by simp only [Host.refused_local, refusal_of, bind_ok], ⟨here, rfl, _, record, tail, timed, onTime, rfl⟩,
      ⟨rfl, .inl rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- What is written where a packet inside the host has its place is no part of a reassembly. -/
theorem IpNativeUnifiedAt.scratch (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
    {memory : im.Reassembly} (written : WroteScratch s memory) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 { s with reasm := { s.reasm with memory } } l h st was but := by
  obtain ⟨_, _, _, _, gives, reads, reads', long, same⟩ := written
  have at_ := atSt.routedAt.scratch gives reads reads' long same
  exact { atSt with inv := atSt.native (q' := st.q) at_ rfl (.refl s) }

/-- **The first message owed that is for the host itself is taken in.** Wherever it is written on its way, the calls return and are
on the record. One message fewer is owed, and all that goes up is an ICMP error. -/
theorem IpNativeUnifiedAt.takes_first {s : stackOn! lm im}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s.ip l h st .none but)
        (quiet : EventTailFrom (IpEvQuiet True) l₀ l)
    (within : callNow now = now) (here : s.ip.host.now = now) {place : Usize}
    (first : fictionet_stack.tx.Stack.first_owed_inside lm.mem im.mem s = ok place) (owed : place ≠ s.ip.host.icmp.len) :
    ∃ bytes, icmp.Icmp.bytes_at (ipMem im) s.ip.host.icmp place = ok bytes ∧
      ∀ {out : Slice U8} {memory}, out.length = bytes.length → WroteScratch s.ip memory →
        ∃ host packet a next q, Host.emit_icmp_at (ipMem im) s.ip.host now place out = ok (host, packet) ∧
          Host.arrive_local (ipMem im) host now packet = ok (a, next) ∧
          next.icmp.len.val + 1 = s.ip.host.icmp.len.val ∧
          IpLayerQueue.framesOwed (ipMem im) next.icmp < IpLayerQueue.framesOwed (ipMem im) s.ip.host.icmp ∧
          OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l st now
            { s.ip with host := next, reasm := { s.ip.reasm with memory } } (h ++ answer a) q .none but ∧
          IpLayerTop.BringsError a ∧ routing next = routing s.ip.host ∧
          owedAway c₀ { st with q } now.val = owedAway c₀ st now.val := by
  obtain ⟨_, medium, apart⟩ := first_owed_inside_apart first owed
  obtain ⟨_, found, before, where_⟩ := first_owed_inside_reads atSt.routedAt medium apart
  cases Library.ok_inj (first.symm.trans found)
  obtain ⟨_, message, self⟩ := where_.resolve_left owed
  obtain ⟨bytes, read, same⟩ := message.bytes_run
  refine ⟨bytes, read, fun {out memory} length written => ?_⟩
  rw [here] at before self
  obtain ⟨host, packet, a, next, q, leaves, arrives, one, fewer, ⟨clock, six, es, record, rest⟩, up⟩ :=
    atSt.owed_inside quiet within here message before self (length.trans (by rw [← same, wire_length]))
  exact ⟨host, packet, a, next, q, leaves, arrives, one, fewer, ⟨clock, six, es, record.scratch written, rest⟩, up⟩

end StackGlue.Poll
