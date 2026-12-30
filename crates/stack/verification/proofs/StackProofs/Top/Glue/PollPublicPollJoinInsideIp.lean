import IpLayer.Top.RingSize
import StackProofs.Top.Glue.PollNativeUnifiedIpInside
import StackProofs.Top.Glue.PollNativeUnifiedIpCallsInTime
import StackProofs.Top.Glue.PollNativeUnifiedIpTick
import StackProofs.Top.Glue.PollPublicPollJoinIpOwed
import StackProofs.Top.Glue.PollPublicPollJoinRxLayers

/-! # A message owed to the host itself, as IP's part of a public step

What the drain of these messages calls at the time of the stack goes on IP's record since the step began: the message is taken
in, and an ICMP error that a transport hands back changes nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open IpLayerTop Machines Machines.Calls
open FictionetSpec.Ip.Host (destination4)
open StackEffect.Tx (ipMem WroteScratch)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackIpLessons (ipTold)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {T : U64} {errsOnly : Prop} {older : List StackBoundary.Frame → Prop}

/-- IP since the step began, without what is known of its clock. -/
abbrev PublicIpTimed (m : PublicModel p) (T : U64) : StackDriven.IpState p.ip → List PollIpEv → Prop :=
  LayerTimed (PublicIpKept m) m.ipClockRules T m.ipLog m.ipEvents

/-- The same while the host takes in what it sent itself: the next hop of a message owed to the host itself is not read
(`OwesInside`). -/
abbrev PublicIpInside (m : PublicModel p) (T : U64) (errsOnly : Prop) (older : List StackBoundary.Frame → Prop) :
    StackDriven.IpState p.ip → List PollIpEv → Prop :=
  LayerTimed (IpOwedSent (IpQuietFrom True (IpInsideRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart T.val errsOnly older)
      m.ipLog)
    (ipOffTurn m.ipLog)) m.ipClockRules T m.ipLog m.ipEvents

theorem publicIp_inside {ip : StackDriven.IpState p.ip} {h : List PollIpEv}
    (start : ∀ {c e4 e6 r4 r6 l h st}, IpNativeUnifiedAt m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart c e4 e6 r4 r6 ip l h
        st →
      older (owedAway m.base.ipCfg st T.val)) : PublicIpTimed m T ip h → PublicIpInside m T False older ip h :=
  fun ⟨l, ⟨⟨⟨_, _, _, _, _, _, atSt⟩, quiet⟩, sent⟩, stamped⟩ =>
      ⟨l, ⟨⟨atSt.inside (start atSt), quiet.mono (·.mono fun _ => trivial)⟩, sent⟩, stamped⟩

/-- **When no message owed is for the host itself any more**, IP is as at the start of a step, and what it owes is `older`. -/
theorem publicIp_settled {s : stackOn! p.link p.ip} {h : List PollIpEv} (at_ : PublicIpInside m T errsOnly older s.ip h)
    (here : s.ip.host.now = T) {away : Bool} (medium : fictionet_stack.Stack.is_ip_medium p.link.mem p.ip.mem s = ok away)
    (apart : (m.base.ipCfg.loopback && away) = false) (takes : m.Apart)
    (none_ : s.ip.host.icmp.len.val = 0 ∨ fictionet_stack.tx.Stack.first_owed_inside p.link.mem p.ip.mem s = ok
        s.ip.host.icmp.len) :
    PublicIpTimed m T s.ip h ∧ OwesOf older s.ip := by
  subst here
  obtain ⟨l, ⟨⟨rel, quiet⟩, sent⟩, stamped⟩ := at_
  obtain ⟨_, _, _, _, _, _, atSt, -⟩ := id rel
  have ⟨settled, none_⟩ := rel.settled medium (atSt.loopback_eq ▸ apart) none_
  exact ⟨⟨l, ⟨⟨settled, quiet.mono (·.mono fun _ => takes)⟩, sent⟩, stamped⟩, none_⟩

/-- The queue for the messages IP owes has the places it started with. -/
theorem IpNativeUnifiedAt.ring {ip : StackDriven.IpState p.ip} {c e4 e6 r4 r6 l h st was but}
    (atSt : IpNativeUnifiedAt m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart c e4 e6 r4 r6 ip l h st was but) :
    ip.host.icmp.count.val = m.base.ring := by
  obtain ⟨_, start, same⟩ := routedRuns_ring atSt.runs.runs
  rw [← atSt.inv.ringFrozen, same, m.base.ipRing _ start.2.2.2.2.2.2.2.2]

theorem publicIp_ring {ip : StackDriven.IpState p.ip} {h : List PollIpEv} (at_ : PublicIpInside m T errsOnly older ip h) :
    ip.host.icmp.count.val = m.base.ring :=
  have ⟨_, ⟨⟨⟨_, _, _, _, _, _, atSt, _⟩, _⟩, _⟩, _⟩ := at_
  atSt.ring

/-- IP owes no more messages than its queue has places. -/
theorem publicIp_count {ip : StackDriven.IpState p.ip} {h : List PollIpEv} (at_ : PublicIpInside m T errsOnly older ip h) :
    ip.host.icmp.len.val ≤ m.base.ring := by
  rw [← publicIp_ring at_]
  obtain ⟨_, ⟨⟨⟨_, _, _, _, _, _, atSt, -⟩, -⟩, -⟩, -⟩ := at_
  exact atSt.inv.owed.len_le

/-- IP while the host takes in what it sent itself, and at most `left` messages are still owed. Of the frames owed at first,
`frames` if that is given, each message taken in was one or more. -/
abbrev PublicIpLeft (m : PublicModel p) (T : U64) (errsOnly : Prop) (older : List StackBoundary.Frame → Prop) (frames : Option Nat)
    (left : Nat) (ip : StackDriven.IpState p.ip)
    (h : List PollIpEv) : Prop :=
  PublicIpInside m T errsOnly older ip h ∧ PublicAtMost p T ip h ∧ ip.host.icmp.len.val ≤ left ∧
    ∀ n ∈ frames, IpLayerQueue.framesOwed (ipMem p.ip) ip.host.icmp + m.base.ring ≤ n + left

theorem publicIp_opens {ip : StackDriven.IpState p.ip} {h : List PollIpEv}
    (start : ∀ {c e4 e6 r4 r6 l h st}, IpNativeUnifiedAt m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart c e4 e6 r4 r6 ip l h
        st →
      older (owedAway m.base.ipCfg st T.val)) :
    PublicIpSince m T ip h → PublicIpLeft m T False older (some (IpLayerQueue.framesOwed (ipMem p.ip) ip.host.icmp)) m.base.ring ip
        h :=
  fun ⟨since, most⟩ =>
    have inside := publicIp_inside start since
    ⟨inside, most, publicIp_count inside, fun _ is => by cases is; exact le_rfl⟩

theorem publicIp_left_reads {frames : Option Nat} {left : Nat} : PublicIpReads m (PublicIpLeft m T errsOnly older frames left) :=
  fun ⟨⟨_, ⟨⟨⟨_, _, _, _, _, _, atSt, _⟩, _⟩, _⟩, _⟩, _⟩ => ⟨_, atSt.kept, _, atSt.control.crossed⟩

/-- What a call at the stack's time put on the record belongs to the step. -/
theorem OnRecordAt.timed {c e4 e6 r4 r6 st q was but but'} {ip next : StackDriven.IpState p.ip} {l : List IpNativeRoutedEv}
    {h xs : List PollIpEv} (within : callNow T = T) (behind : ip.host.now.val ≤ T.val)
    (before : IpNativeUnifiedAt m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart c e4 e6 r4 r6 ip (m.ipLog ++ l)
      (m.ipEvents ++ h) st was but') (sent : ipOffTurn (m.ipLog ++ l) = ipOffTurn m.ipLog)
    (stamped : Stamped m.ipClockRules m.ipLog T (m.ipLog ++ l))
    (on : OnRecordAt m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart c e4 e6 r4 r6 m.ipLog (m.ipLog ++ l) st T next
      (m.ipEvents ++ h ++ xs) q .none but) (aims : ∀ b, but b → st.ToSelf m.base.ipCfg T.val (aimOf b))
    (owes : OwesInside errsOnly older m.base.ipCfg { st with q } T.val) : PublicIpInside m T errsOnly older next (h ++ xs) := by
  obtain ⟨es, record, tail, timed, onTime, silent⟩ := on.inside before aims owes
  have clock : m.ipClockRules.clock (m.ipLog ++ l) T = T.val := by
    have time : callTime T = T.val := (callNow_val T).symm.trans (congrArg (·.val) within)
    rw [Rfc.clock, time, ← before.now_eq]; omega
  exact .grow stamped ⟨⟨record, tail⟩, by rw [ipOffTurn_append, sent, silent, List.append_nil]⟩
    (clock ▸ ipOwnClock_at timed) (clock ▸ onTime)

/-- The same for the first call of a step. -/
theorem OnRecordAt.starts {c e4 e6 r4 r6 st q was but but'} {ip next : StackDriven.IpState p.ip} {xs : List PollIpEv}
    (within : callNow T = T)
    (here : ip.host.now = T) (before : IpNativeUnifiedAt m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart c e4 e6 r4 r6 ip
        m.ipLog
      m.ipEvents st was but')
    (on : OnRecordAt m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart c e4 e6 r4 r6 m.ipLog m.ipLog st T next
      (m.ipEvents ++ xs) q .none but) (aims : ∀ b, but b → st.ToSelf m.base.ipCfg T.val (aimOf b))
    (owes : OwesInside errsOnly older m.base.ipCfg { st with q } T.val) : PublicIpInside m T errsOnly older next xs := by
  rw [← List.append_nil m.ipLog, ← List.append_nil m.ipEvents] at before
  exact OnRecordAt.timed (l := []) (h := []) within (by rw [here]) before (by rw [List.append_nil])
      (by rw [List.append_nil]; exact .refl ..)
    (by rwa [List.append_nil, List.append_nil]) aims owes

/-- A call at the time of the step that nothing passes in. -/
private theorem PublicIpTimed.quiet {ip next : StackDriven.IpState p.ip} {h : List PollIpEv} (at_ : PublicIpTimed m T ip h)
    (call : ∀ {l h}, IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart ip l h →
      ∃ es, IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart next (l ++ es) h ∧
        (∀ e ∈ es, IpEvQuiet m.Apart e) ∧ m.ipClockRules.At (m.ipClockRules.clock l T) es) : PublicIpTimed m T next h := by
  obtain ⟨l, ⟨⟨rel, quiet⟩, sent⟩, stamped⟩ := at_
  obtain ⟨es, after, tail, timed⟩ := call rel
  have silent : ipOffTurn es = [] := ipOnTurn (more := []) rel (by rw [List.append_nil]; exact after) ⟨rfl, rfl⟩
  exact .silent stamped ⟨⟨after, quiet.append tail⟩, by rw [ipOffTurn_append, sent, silent, List.append_nil]⟩ timed
    (rel.calledInTime after (ipOwnClock_at_outside (fun e inside => (tail e inside).2.1) timed)).onTime

/-- **The clock moves to the time of the step, and the reassemblies whose time is over end.** -/
theorem publicIp_settles {ip ended : StackDriven.IpState p.ip} {host} (within : callNow T = T)
    (clock : ip.host.now.val ≤ T.val) (ticks : Host.set_now (ipMem p.ip) ip.host T = ok host)
    (ends : Ip.expire (ipMem p.ip) { ip with host } T = ok ended) {h : List PollIpEv} (at_ : PublicIpTimed m T ip h) :
    PublicIpTimed m T ended h ∧ ended.host.now = T := by
  have time : callTime T = T.val := (callNow_val T).symm.trans (congrArg (·.val) within)
  have moved : host.now.val = T.val := by
    rw [IpLayerHost.set_now_now_val _ _ _ _ ticks, within, Nat.max_eq_right clock]
  have low : host.now.val ≤ ended.host.now.val := IpLayerTop.expire_clock StackDriven.ipMem_laws ends
  have high := (ip_expire_keeps ends moved.le time.le).1
  refine ⟨(at_.quiet fun rel => ipNativeUnifiedRel_ticked rel (time ▸ clock) ticks).quiet fun rel => ?_,
    UScalar.eq_of_val_eq (high.antisymm (moved ▸ low))⟩
  obtain ⟨es, after, -, quiet, timed⟩ := ipNativeUnifiedRel_expired rel (time ▸ moved.le) ends
  exact ⟨es, after, quiet, timed⟩

/-- **IP takes in the first message that it owes the host itself.** -/
theorem publicIp_takes_owed {s : stackOn! p.link p.ip} (within : callNow T = T) (here : s.ip.host.now = T) {place : Usize}
    (first : fictionet_stack.tx.Stack.first_owed_inside p.link.mem p.ip.mem s = ok place) (owed : place ≠ s.ip.host.icmp.len)
        {bytes out : Slice U8}
    (read : icmp.Icmp.bytes_at (ipMem p.ip) s.ip.host.icmp place = ok bytes) (length : out.length = bytes.length) {memory}
    (written : WroteScratch s.ip memory) {host next packet a}
    (leaves : Host.emit_icmp_at (ipMem p.ip) s.ip.host T place out = ok (host, packet))
    (arrives : Host.arrive_local (ipMem p.ip) host T packet = ok (a, next)) {h : List PollIpEv}
    (at_ : PublicIpInside m T errsOnly older s.ip h) :
    PublicIpInside m T errsOnly older { s.ip with host := next, reasm := { s.ip.reasm with memory } } (h ++ answer a) ∧ next.now = T
        ∧
      next.icmp.len.val + 1 = s.ip.host.icmp.len.val ∧
      IpLayerQueue.framesOwed (ipMem p.ip) next.icmp < IpLayerQueue.framesOwed (ipMem p.ip) s.ip.host.icmp ∧
      IpLayerTop.BringsError a ∧ IpLayerTop.routing next = IpLayerTop.routing s.ip.host ∧
      (errsOnly → a ≠ .Done) := by
  obtain ⟨l, ⟨⟨⟨_, _, _, _, _, _, atSt, owes⟩, quiet⟩, sent⟩, stamped⟩ := at_
  obtain ⟨_, found, rest⟩ := atSt.takes_first quiet within here first owed
  cases Library.ok_inj (read.symm.trans found)
  obtain ⟨_, _, _, _, _, left, came, fewer, frames, record, up, routed, stays, keep⟩ := rest length written
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (leaves.symm.trans left)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (arrives.symm.trans came)
  exact ⟨record.timed within (by rw [here]) atSt sent stamped (fun _ => id)
    ⟨fun is => (keep (owes.errs is)).2, stays ▸ owes.away⟩, record.1, fewer, frames, up, routed, fun is => (keep (owes.errs is)).1⟩

/-- **An ICMP error handed back to IP** changes nothing, and is on the record. -/
theorem publicIp_error_back {ip : StackDriven.IpState p.ip} (within : callNow T = T) (here : ip.host.now = T) {protocol e why}
    (back : RfcFormIpReading.ipBackUp why (.Upward (.Error protocol e))) :
    Host.refused_local (ipMem p.ip) ip.host T why = ok ip.host ∧
      ∀ {h : List PollIpEv}, PublicIpInside m T errsOnly older ip h → PublicIpInside m T errsOnly older ip
          (h ++ [.above (.refusal why)]) := by
  obtain rfl : why = .Neither (.Upward (.Error protocol e)) := by
    rcases back with is | ⟨_, _, no, -⟩
    · exact is
    · cases no
  refine ⟨by simp only [Host.refused_local, refusal_of, bind_ok], fun ⟨l, ⟨⟨⟨_, _, _, _, _, _, atSt, owes⟩, quiet⟩, sent⟩,
      stamped⟩ => ?_⟩
  obtain ⟨_, _, -, record, -, -, same⟩ := atSt.back_inside quiet within here (record := .Error protocol e) nofun nofun (fun _ => id)
      back
  obtain ⟨rfl, rfl⟩ := same ⟨_, _, rfl⟩
  exact record.timed within (by rw [here]) atSt sent stamped (fun _ => id) owes

/-- **IP takes a path report** in between, and owes as many messages as before. -/
theorem publicIp_inside_told {ip : StackDriven.IpState p.ip} {h : List PollIpEv} (behind : ip.host.now.val ≤ callTime T)
    (report : fictionet_interface_datagrams.TooBig) (at_ : PublicIpInside m T errsOnly older ip h) :
    ∃ next, Ip.path_too_big (ipMem p.ip) ip T report = ok next ∧ next.host.now.val ≤ callTime T ∧
      next.host.icmp.len = ip.host.icmp.len ∧
      IpLayerQueue.framesOwed (ipMem p.ip) next.host.icmp = IpLayerQueue.framesOwed (ipMem p.ip) ip.host.icmp ∧
      PublicIpInside m T errsOnly older next (h ++ [.above (.call (.pathTooBig report)), .up (.answer .taken)]) := by
  obtain ⟨l, ⟨⟨⟨_, _, _, _, _, _, atSt, owes⟩, quiet⟩, sent⟩, stamped⟩ := at_
  obtain ⟨next, es, q, ran, clock, table, owed, after, tail, timed, onTime⟩ := atSt.path_too_big T report
  have silent : ipOffTurn es = [] := (IpLogShows.of_kept atSt.kept after.kept).on_turn ⟨rfl, rfl⟩
  refine ⟨next, ran, by rw [clock, Rfc.clock, ← atSt.now_eq]; exact max_le le_rfl behind, UScalar.eq_of_val_eq ?_, ?_, .grow stamped
    ⟨⟨⟨_, _, _, _, _, _, after.forget fun b self => (atSt.same_self after table).mpr self,
      fun is => (owes.errs is).still (atSt.same_self after table) owed, owedAway_same (atSt.same_self after table) owed ▸ owes.away⟩, quiet.append tail⟩,
      by rw [ipOffTurn_append, sent, silent, List.append_nil]⟩ timed onTime⟩
  · rw [← after.inv.owed.messages, owed]; exact atSt.inv.owed.messages
  · rw [after.inv.owed.framesOwed, atSt.inv.owed.framesOwed]; exact congrArg List.length owed

theorem publicIp_left_told {frames : Option Nat} {left : Nat} {ip : StackDriven.IpState p.ip} {h : List PollIpEv}
    (report : fictionet_interface_datagrams.TooBig) (at_ : PublicIpLeft m T errsOnly older frames left ip h) :
    ∃ next q a, (ipTold (ipMem p.ip)).told ip T report = ok next ∧
      PublicIpLeft m T errsOnly older frames left next (h ++ [.above (.call q), .up (.answer a)]) ∧
      ipLessonCall q = true ∧ ipLessonAnswer a = true := by
  obtain ⟨next, ran, clock, count, same, inside⟩ := publicIp_inside_told at_.2.1.1 report at_.1
  exact ⟨next, _, _, ran, ⟨inside, ⟨clock, at_.2.1.2.append (by simp [NoUnitAbove])⟩, count ▸ at_.2.2.1, same ▸ at_.2.2.2⟩, rfl,
      rfl⟩

end StackGlue.Poll
