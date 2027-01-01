import IpLayer.Effect.Ip.Wrap
import IpLayer.Top.FrameGone
import IpLayer.Top.Ready
import IpLayer.Top.Routed.Prepares

/-! # The queue of owed messages is ready for a report

`HeadReady`: a report that IP makes now finds its place without a drop. `prepare` leaves IP so, and so does giving up the
first message. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerFrontFitting IpLayerQueue

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host next : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : Nat} {owed : List StackBoundary.Frame}

/-- At the time `now` the queue has a place free, or its first message fits its path. What was learned about IPv6 paths is as old
as `now`. -/
structure HeadReady (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : Nat)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  clock : host.has_pmtu6 = true → host.now.val = now
  room : ∃ owed, Owes mem host.icmp owed ∧ RoomOrFits mem host owed

namespace HeadReady

theorem fits (ready : HeadReady mem now host) (owes : Owes mem host.icmp owed) : RoomOrFits mem host owed := by
  obtain ⟨_, same, room⟩ := ready.room
  rwa [owes.unique same]

/-- It stays so while the same messages are owed, the paths take what they took and the clock does not pass `now`. -/
theorem kept (ready : HeadReady mem now host) (paths : paths6 next = paths6 host) (later : host.now.val ≤ next.now.val)
    (most : next.now.val ≤ now) (owes : Owes mem host.icmp owed) (still : Owes mem next.icmp owed)
    (most_eq : next.icmp.most = host.icmp.most) : HeadReady mem now next := by
  have clock (some_ : host.has_pmtu6 = true) : next.now = host.now :=
    UScalar.eq_of_val_eq (by have := ready.clock some_; omega)
  refine ⟨fun some_ => ?_, owed, still, (ready.fits owes).imp ?_ fun fits f rest first =>
    (fits f rest first).imp_left (·.same paths clock)⟩
  · replace some_ : host.has_pmtu6 = true := (congrArg (·.2.2.1) paths).symm.trans some_
    rw [clock some_, ready.clock some_]
  · rw [most_eq, ← still.messages, ← owes.messages]; exact id

/-- A packet for the host itself is written without a change to what IP owes or to what paths take. -/
theorem wrapped {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {out out' : Slice U8} {call : U64}
    (ready : HeadReady mem now host)
    (run : Host.wrap mem host call rq out = ok (next, out')) (most : next.now.val ≤ now) : HeadReady mem now next := by
  obtain ⟨_, owes, -⟩ := ready.room
  obtain ⟨_, _, _, _, _, _, is, -, rfl⟩ := IpEffect.host_wrap_writes run
  exact ready.kept rfl (by dsimp only; rw [is]; exact Nat.le_max_left ..) most owes owes rfl

/-- It stays so when the first message is given up, once a place is free or no message is ready. -/
theorem unsent {ip after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {call : U64} {why : fictionet_interface_datagrams.SendRefusal}
    {start} {unit} (ready : HeadReady mem now ip.host) (clock : ip.host.now.val ≤ (Machines.callNow call).val)
    (offered : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem start call = ok (some unit, ip))
    (given : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent mem ip call why = ok after)
    (eased : after.host.icmp.len < after.host.icmp.most ∨ Ip.ready mem after call = ok false) : HeadReady mem now after.host := by
  obtain ⟨_, owes, -⟩ := ready.room
  obtain ⟨left, still⟩ : ∃ left, Owes mem after.host.icmp left := by
    obtain ⟨-, -, same⟩ | ⟨none_, -⟩ := IpEffect.unsent_gone given
    · exact ⟨_, same ▸ owes⟩
    · exact ⟨_, (unsent_owes none_ owes given).2⟩
  refine ⟨?_, left, still, eased.imp id fun quiet => ?_⟩
  · obtain ⟨_, _, rfl⟩ := IpEffect.unsent_writes given
    exact ready.clock
  · obtain rfl := (still.none_iff (IpEffect.unsent_ready clock offered given quiet).1).mp (IpEffect.unsent_ready clock offered given quiet)
    exact nofun

end HeadReady

/-- `prepare` leaves the queue ready. -/
theorem Prepared.head {c₀ : Config} {h : Hosted} {call : U64} {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st st' : IpEvolvedState}
    {o es} (prepared : Prepared mem c₀ h call s st o es s' st') : HeadReady mem call.val s'.host :=
  ⟨fun some_ => congrArg _ (prepared.aged some_), _, prepared.at_.inv.owed, .inr prepared.fits⟩

#print axioms HeadReady.kept
#print axioms HeadReady.wrapped
#print axioms HeadReady.unsent
#print axioms Prepared.head

end IpLayerTop
