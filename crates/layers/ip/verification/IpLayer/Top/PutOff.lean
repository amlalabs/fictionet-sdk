import IpLayer.Effect.New
import IpLayer.Lemmas.DeferralKept
import IpLayer.Lemmas.Expire
import IpLayer.Top.Join.Retries
import IpLayer.Top.Rfc.NoticeAddress

/-! # A message IP owes, put off by the layer below

When the layer below cannot take the first message IP owes, IP keeps the message's next hop and when
to offer it again (`deferred_for`). `PutOff ip t hop`: at the time `t` IP still waits with a message
to `hop`. `wake_put_off`: IP owes a message and its wake is later than `t`, so it waits at `t` with
that message. Every other law says what one call may do to a wait: only `deferred_for` starts one,
for the message `prepare` offered, and `unblocked` and a new configuration end it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerMoves IpLayerExpire
open FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {t : U64} {hop : List UInt8}

/-- At `t` IP still waits to offer a message to `hop` again: until a later time, or until the layer
below makes progress. -/
def PutOff (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (t : U64) (hop : List UInt8) : Prop :=
  ∃ to_ retry, ip.retry = some (to_, retry) ∧ addrOf to_ = hop ∧ ∀ a, retry = .At a → t < a

/-- IP was told to wait, and not for which hop. No call of the stack leaves IP so. -/
def PutOffUnnamed (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  ip.retry = none ∧ ip.deferred_at ≠ core.num.U64.MAX

/-- IP waits with nothing: the layer below has not put off any message of IP. -/
def NoWait (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  ip.retry = none ∧ ip.deferred_at = core.num.U64.MAX

/-- IP waiting with nothing has no message put off, named or unnamed. -/
theorem NoWait.not_put_off (waits : NoWait ip) : ¬ PutOff ip t hop ∧ ¬ PutOffUnnamed ip := by
  simp [PutOff, PutOffUnnamed, waits.1, waits.2]

/-- IP owes a message and its wake is later than `t`: it waits at `t` with the first one it owes. -/
theorem wake_put_off {f : StackBoundary.Frame} {more : List StackBoundary.Frame} {wake : U64}
    (owes : IpLayerQueue.Owes mem ip.host.icmp (f :: more))
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem ip = ok wake)
    (later : t < wake) : PutOff ip t f.nextHop ∨ PutOffUnnamed ip := by
  obtain ⟨timers, run, upTo, -⟩ := IpEffect.ip_wake_timers run
  obtain ⟨_, read, -, first⟩ := IpLayerQueue.front_spec mem ip.host.icmp _ owes
  obtain ⟨unit, rfl, -, -, named, -⟩ := first f more rfl
  have some_ : ip.host.icmp.len ≠ 0#usize := by
    intro none_
    have size := owes.frames_len
    simp [none_] at size
  have never (zero : (ok 0#u64 : Result U64) = ok timers) : False := by
    cases Library.ok_inj zero
    scalar_tac
  rw [IpEffect.ipWake, ite_eq_right some_] at run
  cases waits : ip.retry with
  | none =>
    refine .inr ⟨waits, fun cleared => never ?_⟩
    simpa [waits, cleared] using run
  | some held =>
    obtain ⟨to_, retry⟩ := held
    simp only [waits, read, bind_ok, IpLayerDropTo.same_hop_spec, named, decide_eq_true_eq] at run
    split at run
    · next same =>
      refine .inl ⟨to_, retry, waits, same, ?_⟩
      rintro a rfl
      have value := IpEffect.wake_at_value ip _ _ run
      simp only [IpEffect.wakeRetryAt] at value
      scalar_tac
    · exact (never run).elim

/-- A hop is known by its octets. -/
theorem addrOf_inj {a b : fictionet_core.addresses.Address} (same : addrOf a = addrOf b) : a = b := by
  have octet : Function.Injective fun x : U8 => UInt8.ofBitVec x.bv := fun x y same => by
    cases x; cases y; simpa using same
  have length := congrArg List.length same
  cases a <;> cases b <;> simp [addrOf] at length
  all_goals exact congrArg _ (Std.Array.ext _ _ (List.map_injective_iff.mpr octet same))

/-- An IPv6 hop whose first octet is not `ff` is no group. -/
theorem no_group6 {hop : Std.Array U8 16#usize} (single : hop.val[0]'(by simp) ≠ 255#u8) :
    multicast6 (addrOf (.V6 hop)) = false := by
  unfold multicast6 addrOf
  rw [byteAt_wire hop.val 0 (by simp)]
  exact beq_eq_false_iff_ne.mpr fun is => single (UScalar.eq_of_val_eq is)

/-- After a call that keeps the deferral or clears it IP waits only as it did before. -/
theorem _root_.IpLayerMoves.DeferralKept.put_off (kept : DeferralKept ip ip') (put : PutOff ip' t hop) (later : U64) :
    PutOff ip' later hop ↔ PutOff ip later hop := by
  obtain ⟨to_, retry, waits, -⟩ := put
  rcases kept with ⟨-, same⟩ | ⟨-, cleared⟩
  · unfold PutOff; rw [same]
  · simp [cleared] at waits

/-- A call that keeps the deferral or clears it leaves no wait without its hop. -/
theorem _root_.IpLayerMoves.DeferralKept.named (kept : DeferralKept ip ip') (named : ¬ PutOffUnnamed ip) :
    ¬ PutOffUnnamed ip' := by
  unfold DeferralKept at kept
  unfold PutOffUnnamed at *
  grind

/-! ### What each call may do to a wait -/

theorem arrive_deferral (laws : MemLaws mem) {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
      mem).arrive ip now below = ok (a, ip')) : DeferralKept ip ip' :=
  (ip_arrive_moves laws run).1.moves.deferral

/-- `prepare` offered the first message and the layer below put it off: IP waits with that message,
to the time it was told, and with no other. -/
theorem deferred_for_put_off (laws : MemLaws mem) {unit offered retry}
    (prepared : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem ip now =
      ok (some unit, offered))
    (put : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for mem offered now
      retry = ok ip') :
    ¬ PutOffUnnamed ip' ∧ (PutOff ip' t hop ↔
      addrOf unit.requested.next_hop = hop ∧ ∀ a, retry = .At a → t < a) := by
  have first := (prepare_deferral laws prepared).2 unit rfl
  obtain ⟨_, _, deferred, read, rfl⟩ := IpEffect.ip_deferred_for_effect put
  obtain ⟨_, same, -⟩ := IpEffect.ip_deferred_effect mem offered now
  cases Library.ok_inj (deferred.symm.trans same)
  cases Library.ok_inj (read.symm.trans first)
  simp [PutOffUnnamed, PutOff, and_assoc]

private theorem keep_no_wait (kept : DeferralKept ip ip') (waits : NoWait ip) : NoWait ip' := by
  rcases kept with ⟨deferred', retry'⟩ | ⟨deferred', retry'⟩
  · exact ⟨retry'.trans waits.1, deferred'.trans waits.2⟩
  · exact ⟨retry', deferred'⟩

/-- After `unblocked` IP waits with nothing. -/
theorem unblocked_no_wait
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked mem ip = ok ip') :
    NoWait ip' := by
  rw [IpEffect.ip_unblocked_effect] at run
  cases Library.ok_inj run
  exact ⟨rfl, rfl⟩

/-- After `unblocked` IP waits with nothing. -/
theorem unblocked_not_put_off
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked mem ip = ok ip') :
    ¬ PutOff ip' t hop ∧ ¬ PutOffUnnamed ip' :=
  (unblocked_no_wait run).not_put_off

/-- A new IP waits with nothing. -/
theorem new_no_wait {config limits arenas} (run : Ip.new mem config limits arenas = ok (some ip)) :
    NoWait ip := by
  cases IpEffect.ip_new_to_run mem config limits arenas _ run with
  | created _ _ _ _ _ _ _ _ deferred retry => exact ⟨retry, deferred⟩

/-- After a new configuration IP waits with nothing. -/
theorem configured_no_wait (run : Ip.configured mem ip = ok ip') : NoWait ip' := by
  obtain ⟨_, run⟩ := IpEffect.configured_to_run mem ip ip' run
  rw [run.outEq]
  exact ⟨rfl, rfl⟩

/-- A new IP waits with nothing. -/
theorem new_not_put_off {config limits arenas} (run : Ip.new mem config limits arenas = ok (some ip)) :
    ¬ PutOff ip t hop ∧ ¬ PutOffUnnamed ip :=
  (new_no_wait run).not_put_off

private theorem timed_put_off (kept : DeferralKept ip ip')
    (timed : ∀ hop, ip'.retry ≠ some (hop, .OnLowerProgress)) (put : PutOff ip' t hop) :
    PutOff ip t hop ∧ ∃ later, ¬ PutOff ip later hop := by
  refine ⟨(kept.put_off put t).mp put, ?_⟩
  obtain ⟨to_, until_ | _, waits, -⟩ := put
  · refine ⟨until_, fun ⟨_, _, held, _, before⟩ => lt_irrefl until_ (before until_ ?_)⟩
    rcases kept with ⟨-, same⟩ | ⟨-, cleared⟩
    · simp_all
    · simp [cleared] at waits
  · exact absurd waits (timed to_)

/-- After the layer below made progress IP waits only if it did before, and to a time. -/
theorem lower_progress_put_off
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem ip = ok ip')
    (put : PutOff ip' t hop) : PutOff ip t hop ∧ ∃ later, ¬ PutOff ip later hop :=
  timed_put_off (ip_lower_progress_moves (now := t) (learns := False) run).deferral (IpEffect.ip_lower_progress_timed run) put

/-- After a notice of the layer below IP waits only if it did before, and to a time. -/
theorem notice_put_off (laws : MemLaws mem) {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (notice : ∀ packet, below ≠ .Packet packet)
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
      mem).arrive ip now below = ok (a, ip'))
    (put : PutOff ip' t hop) : PutOff ip t hop ∧ ∃ later, ¬ PutOff ip later hop := by
  obtain ⟨link, timed⟩ := ip_arrive_moves laws run
  refine timed_put_off link.moves.deferral ?_ put
  cases below with
  | Packet packet => exact absurd rfl (notice packet)
  | _ => exact timed.2

/-- After the notice that a hop is unreachable IP does not wait for that hop. -/
theorem unreachable_put_off {failed : fictionet_interface_packets.AddressUnreachable (Slice U8)} {a}
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
      mem).arrive ip now (.Unreachable failed) = ok (a, ip')) : ¬ PutOff ip' t (addrOf failed.next_hop) := by
  intro put
  replace run : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    mem ip now (.Unreachable failed) = ok (a, ip') := run
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at run
  rw [Machines.call_time_eq, bind_ok] at run
  obtain ⟨_, lost, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, next, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨_, -, rfl⟩ := IpLayerDropTo.unreachable_ran lost
  obtain ⟨_, _, waits, same, -⟩ := (lower_progress_put_off next put).1
  replace waits : (if ip.retry.any (fun wait => decide (addrOf wait.1 = addrOf failed.next_hop)) then none else ip.retry) =
    some _ := waits
  split at waits
  · cases waits
  · next other => exact other (by simp [waits, same])

/-! ### Calls that keep `NoWait` -/

theorem arrive_no_wait (laws : MemLaws mem) {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
      mem).arrive ip now below = ok (a, ip')) (waits : NoWait ip) : NoWait ip' :=
  keep_no_wait (arrive_deferral laws run) waits

theorem lower_progress_no_wait
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem ip = ok ip')
    (waits : NoWait ip) : NoWait ip' :=
  keep_no_wait (ip_lower_progress_moves (now := 0#u64) (learns := False) run).deferral waits

theorem set_acquiring4_no_wait {acquiring : Bool}
    (run : Ip.set_acquiring4 mem ip acquiring = ok ip') (waits : NoWait ip) : NoWait ip' :=
  keep_no_wait (set_acquiring4_deferral run) waits

theorem emit_no_wait {out out' : Slice U8}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem ip now out = ok (ip', out'))
    (waits : NoWait ip) : NoWait ip' :=
  keep_no_wait (emit_deferral run) waits

theorem unsent_no_wait {why : fictionet_interface_datagrams.SendRefusal}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem ip now why = ok ip')
    (waits : NoWait ip) : NoWait ip' :=
  keep_no_wait (unsent_deferral run) waits

theorem want_no_wait {request : fictionet_interface_datagrams.IpSend U32 Unit}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem ip now request = ok ip')
    (waits : NoWait ip) : NoWait ip' :=
  keep_no_wait (want_deferral run) waits

theorem wrap_no_wait {request : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem ip now request out = ok (ip', out'))
    (waits : NoWait ip) : NoWait ip' :=
  keep_no_wait (wrap_deferral run) waits

theorem prepare_no_wait (laws : MemLaws mem) {next}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem ip now = ok (next, ip'))
    (waits : NoWait ip) : NoWait ip' :=
  keep_no_wait (prepare_deferral laws run).1 waits

theorem expire_no_wait (laws : MemLaws mem) (run : Ip.expire mem ip now = ok ip') (waits : NoWait ip) :
    NoWait ip' :=
  keep_no_wait (ip_expire_moves laws run).deferral waits

theorem path_too_big_no_wait {told : fictionet_interface_datagrams.TooBig}
    (run : Ip.path_too_big mem ip now told = ok ip') (waits : NoWait ip) : NoWait ip' :=
  keep_no_wait (path_too_big_deferral run) waits

theorem refused_no_wait {why}
    (run : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
      mem ip now why = ok ip') (waits : NoWait ip) : NoWait ip' :=
  keep_no_wait (refused_deferral run) waits

theorem release_no_wait {refused : Option (Option Refused)}
    (run : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem ip now refused = ok ip')
    (waits : NoWait ip) : NoWait ip' :=
  keep_no_wait (release_deferral run) waits

theorem take_failed_v6_no_wait {failure}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6 mem ip = ok (failure, ip'))
    (waits : NoWait ip) : NoWait ip' :=
  keep_no_wait (take_failed_v6_deferral run) waits

theorem set_gateway4_no_wait {gateway4 : U32} {learned : Option Redirect4}
    (run : Ip.set_gateway4 mem ip now gateway4 learned = ok ip') (waits : NoWait ip) : NoWait ip' :=
  keep_no_wait (set_gateway4_deferral run) waits

theorem configure6_no_wait {addresses : Slice Cidr6} {gateway6 : U128}
    (run : Ip.configure6 mem ip now addresses gateway6 = ok ip') (waits : NoWait ip) : NoWait ip' :=
  keep_no_wait (configure6_deferral run) waits

#print axioms NoWait.not_put_off
#print axioms unblocked_no_wait
#print axioms new_no_wait
#print axioms arrive_no_wait
#print axioms lower_progress_no_wait
#print axioms set_acquiring4_no_wait
#print axioms emit_no_wait
#print axioms unsent_no_wait
#print axioms want_no_wait
#print axioms wrap_no_wait
#print axioms prepare_no_wait
#print axioms path_too_big_no_wait
#print axioms refused_no_wait
#print axioms release_no_wait
#print axioms take_failed_v6_no_wait
#print axioms configured_no_wait
#print axioms set_gateway4_no_wait
#print axioms configure6_no_wait

end IpLayerTop
