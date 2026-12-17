import StackProofs.Top.Glue.PollNativeIpAdmissionArrive

/-! `prepare`: the clock moves, the messages that outgrew their path leave, and each
reassembly whose time is over ends, with a Time Exceeded for it when its first fragment came. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open StackEffect.Tx (ipMem)
open StackDriven (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB}
  {ip done : StackEffect.StackIp R MB}

/-- A reassembly that ends leaves the number of places. -/
theorem end_slot_count {now : U64} {slot : Usize}
    (run : Ip.end_slot (ipMem R MB) ip slot now = ok done) : done.reasm.count = ip.reasm.count := by
  unfold Ip.end_slot at run
  iterate 4 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨freed, freeing, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]
  change freed.count = ip.reasm.count
  unfold reasm.Reassembly.free at freeing
  iterate 3 obtain ⟨_, _, freeing⟩ := Library.bind_ok_inv freeing
  obtain ⟨⟨_, _⟩, _, freeing⟩ := Library.bind_ok_inv freeing
  obtain ⟨⟨_, _⟩, _, freeing⟩ := Library.bind_ok_inv freeing
  unfold reasm.Reassembly.recount at freeing
  iterate 2 obtain ⟨_, _, freeing⟩ := Library.bind_ok_inv freeing
  rw [← Library.ok_inj freeing]

/-- The slot whose reassembly ends is freed, and no other memory of IP is written. -/
theorem end_slot_free {now : U64} {slot : Usize} (run : Ip.end_slot (ipMem R MB) ip slot now = ok done) :
    reasm.Reassembly.free (ipMem R MB) ip.reasm slot = ok done.reasm := by
  unfold Ip.end_slot at run
  iterate 4 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨freed, freeing, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]; exact freeing

theorem ExpireReaches.trans {now : U64} {first middle last : StackReasm R MB} {a b c : Usize}
    (one : ExpireReaches now first a middle b) (two : ExpireReaches now middle b last c) :
    ExpireReaches now first a last c := by
  induction one with
  | here => exact two
  | kept active live step _ ih => exact .kept active live step (ih two)
  | ended active over free step _ ih => exact .ended active over free step (ih two)

/-- The reassemblies whose time is over end one after the other. -/
theorem IpOwedKept.expire_loop (cut : IpClocksCut call.clock) {now : U64} (time : call.clock now)
    (op : ∃ found, call.op = .prepare found) :
    ∀ (fuel : Nat) (ip : StackEffect.StackIp R MB) (cursor : Usize) {out : _},
      ip.reasm.count.val - cursor.val ≤ fuel → ExpireReaches now call.before.reasm 0#usize ip.reasm cursor →
      Ip.expire_loop (ipMem R MB) ip now cursor = ok out → IpOwedKept call ip.host out.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro ip cursor out enough reached run
    rw [Ip.expire_loop, ite_eq_right (by scalar_tac)] at run
    rw [← Library.ok_inj run]; exact .refl _ _
  | succ fuel ih =>
    intro ip cursor out enough reached run
    rw [Ip.expire_loop] at run
    rcases branch_inv run with ⟨active, run⟩ | ⟨_, run⟩
    swap
    · rw [← Library.ok_inj run]; exact .refl _ _
    obtain ⟨expired, asking, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, ended, run⟩ := Library.bind_ok_inv run
    obtain ⟨after, stepped, run⟩ := Library.bind_ok_inv run
    have value : after.val = cursor.val + 1 := by
      obtain ⟨_, sum, value⟩ := ok_of_spec (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      rw [Library.ok_inj (stepped.symm.trans sum)]; exact value
    have below : cursor.val < ip.reasm.count.val := active
    rcases branch_inv ended with ⟨over, ended⟩ | ⟨live, ended⟩
    · rw [over] at asking
      refine (IpOwedKept.end_slot cut time (fun clock cutting => ⟨now, time, cutting, active, asking,
        .inr ⟨op, reached⟩⟩) ended).trans (ih next after ?_ (reached.trans
          (.ended active asking (end_slot_free ended) stepped (.here _ _))) run)
      rw [end_slot_count ended, value]; omega
    · cases Library.ok_inj ended
      rw [Bool.not_eq_true _ |>.mp live] at asking
      exact ih ip after (by rw [value]; omega) (reached.trans (.kept active asking stepped (.here _ _))) run

theorem IpOwedKept.expire (cut : IpClocksCut call.clock) {now : U64} (time : call.clock now)
    (op : ∃ found, call.op = .prepare found) (mine : ip.reasm = call.before.reasm)
    (run : Ip.expire (ipMem R MB) ip now = ok done) : IpOwedKept call ip.host done.host := by
  unfold Ip.expire at run
  obtain ⟨clock, cutting, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, looped, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]
  exact .expire_loop cut (cut now time clock cutting) op _ ip 0#usize (Nat.le_refl _) (by rw [mine]; exact .here _ _) looped

/-- Only the time a refused send waits for is written. -/
theorem IpOwedQuiet.waking (host : StackDifftest.StackHost R MB) (wake : U64) :
    IpOwedQuiet call host { host with want_wake := wake } :=
  .of_fields (.waking host wake) (.inl rfl) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The clock moves for a path MTU estimate that can end. -/
theorem IpOwedKept.path_mtu_clock (cut : IpClocksCut call.clock) {now : U64} (time : call.clock now)
    (run : Host.path_mtu_clock (ipMem R MB) host now = ok after) : IpOwedKept call host after := by
  unfold Host.path_mtu_clock at run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact (IpOwedQuiet.tick cut time ticked).kept
  · rw [← Library.ok_inj run]; exact .refl _ _

/-- `Ip::prepare` from the host whose clock moved and whose identifiers were aged. -/
def prepareFrom (ip : StackEffect.StackIp R MB) (start : StackDifftest.StackHost R MB) (now : U64) :
    Result (Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)) ×
      StackEffect.StackIp R MB) := do
  let clocked ← Host.path_mtu_clock (ipMem R MB) start now
  let settled ← if clocked.icmp.len != 0#usize then Host.settle_owed (ipMem R MB) clocked now else ok clocked
  let aged ←
    if ip.reasm.earliest != core.num.U64.MAX then do
      let eff ← if now > settled.now then ok now else ok settled.now
      let wake ← reasm.Reassembly.wake (ipMem R MB) ip.reasm
      if wake <= eff then Ip.expire (ipMem R MB) { ip with host := settled } eff
      else ok { ip with host := settled }
    else ok { ip with host := settled }
  let front ← icmp.Icmp.front (ipMem R MB) aged.host.icmp
  match front with
  | none => ok (none, aged)
  | some unit =>
    let eff ← lift (core.cmp.impls.OrdU64.max now aged.host.now)
    match aged.retry with
    | none => if aged.deferred_at = eff then ok (none, aged) else ok (front, aged)
    | some waiting =>
      let (hop, retry) := waiting
      let same ← icmp.same_hop hop unit.requested.next_hop
      if same then
        match retry with
        | .At when =>
          if eff >= when then
            let free ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) aged
            ok (front, free)
          else ok (none, aged)
        | .OnLowerProgress => ok (none, aged)
      else
        let free ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) aged
        ok (front, free)

theorem IpOwedKept.prepare_from (cut : IpClocksCut call.clock) {now : U64} (time : call.clock now)
    (op : ∃ found, call.op = .prepare found) (mine : ip.reasm = call.before.reasm) {offered : _}
    (run : prepareFrom ip host now = ok (offered, done)) : IpOwedKept call host done.host := by
  unfold prepareFrom at run
  obtain ⟨clocked, clocking, run⟩ := Library.bind_ok_inv run
  obtain ⟨settled, settling, run⟩ := Library.bind_ok_inv run
  obtain ⟨aged, aging, run⟩ := Library.bind_ok_inv run
  obtain ⟨front, _, run⟩ := Library.bind_ok_inv run
  have second : IpOwedKept call clocked settled := by
    rcases branch_inv settling with ⟨_, settling⟩ | ⟨_, settling⟩
    · exact .settle (.inr (.inr op)) cut time settling
    · rw [← Library.ok_inj settling]; exact .refl _ _
  have third : IpOwedKept call settled aged.host := by
    refine .timed fun here => ?_
    rcases branch_inv aging with ⟨_, aging⟩ | ⟨_, aging⟩
    · obtain ⟨eff, choice, aging⟩ := Library.bind_ok_inv aging
      have effective : call.clock eff := by
        rcases branch_inv choice with ⟨_, same⟩ | ⟨_, same⟩ <;> rw [← Library.ok_inj same]
        · exact time
        · exact here
      obtain ⟨_, _, aging⟩ := Library.bind_ok_inv aging
      rcases branch_inv aging with ⟨_, aging⟩ | ⟨_, aging⟩
      · exact .expire (ip := { ip with host := settled }) cut effective op mine aging
      · rw [← Library.ok_inj aging]; exact .refl _ _
    · rw [← Library.ok_inj aging]; exact .refl _ _
  refine (IpOwedKept.path_mtu_clock cut time clocking).trans (second.trans (third.trans ?_))
  have freed {free : StackEffect.StackIp R MB} {first : _}
      (unblocked : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) aged =
        ok free) (run : ok (first, free) = ok (offered, done)) : IpOwedKept call aged.host done.host := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at unblocked
    refine .lastIp run ?_
    rw [← Library.ok_inj unblocked]; exact .refl _ _
  cases front with
  | none => exact .lastIp run (.refl _ _)
  | some unit =>
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases waits : aged.retry with
  | none =>
    simp only [waits] at run
    rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩ <;> exact .lastIp run (.refl _ _)
  | some waiting =>
    obtain ⟨hop, retry⟩ := waiting
    simp only [waits] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
    · cases retry with
      | At _ =>
        rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
        · obtain ⟨_, unblocked, run⟩ := Library.bind_ok_inv run
          exact freed unblocked run
        · exact .lastIp run (.refl _ _)
      | OnLowerProgress => exact .lastIp run (.refl _ _)
    · obtain ⟨_, unblocked, run⟩ := Library.bind_ok_inv run
      exact freed unblocked run

/-- Only the time the fragment identifiers age is written. -/
theorem IpOwedQuiet.aged (host : StackDifftest.StackHost R MB) :
    IpOwedQuiet call host { host with ident4_wake := 0#u64 } :=
  .of_fields (.aged host) (.inl rfl) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- `Ip::prepare` keeps the book. -/
theorem IpCallKeeps.prepare {now : U64} {offered : _}
    (run : (ipTakes R MB).LayerInst.prepare ip now = ok (offered, done)) :
    IpCallKeeps (.prepare offered) now ip done := by
  have cut := IpCallClock.cut now ip.host.now
  replace run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) ip now =
    ok (offered, done) := run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at run
  unfold IpCallKeeps
  obtain ⟨clock, cutting, run⟩ := Library.bind_ok_inv run
  have time : IpCallClock now ip.host.now clock := cut now (.inl rfl) clock cutting
  obtain ⟨wake, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨moved, moving, run⟩ := Library.bind_ok_inv run
  have first : IpOwedKept ⟨.prepare offered, now, ip, done⟩ ip.host moved := by
    have waked := (IpOwedQuiet.waking (call := ⟨.prepare offered, now, ip, done⟩) ip.host wake).kept
    rcases branch_inv moving with ⟨_, moving⟩ | ⟨_, moving⟩
    · exact waked.trans (IpOwedQuiet.set_now cut time moving).kept
    · rw [← Library.ok_inj moving]; exact waked
  refine first.trans ?_
  have tail {start : StackDifftest.StackHost R MB}
      (run : prepareFrom ip start clock = ok (offered, done)) :
      IpOwedKept ⟨.prepare offered, now, ip, done⟩ start done.host := .prepare_from cut time ⟨offered, rfl⟩ rfl run
  have forgotten (start : StackDifftest.StackHost R MB) :
      IpOwedKept ⟨.prepare offered, now, ip, done⟩ start { start with ident4_wake := 0#u64 } :=
    (IpOwedQuiet.aged start).kept
  obtain ⟨fields, aged, run⟩ := Library.bind_ok_inv run
  rcases branch_inv aged with ⟨_, aged⟩ | ⟨_, aged⟩
  swap
  · cases Library.ok_inj aged
    exact tail (start := moved) run
  rcases branch_inv aged with ⟨_, aged⟩ | ⟨_, aged⟩
  · obtain ⟨⟨_, ticked⟩, ticking, aged⟩ := Library.bind_ok_inv aged
    cases Library.ok_inj aged
    exact (IpOwedQuiet.tick cut time ticking).kept.trans
      ((forgotten ticked).trans (tail (start := { ticked with ident4_wake := 0#u64 }) run))
  rcases branch_inv aged with ⟨_, aged⟩ | ⟨_, aged⟩
  · obtain ⟨⟨_, ticked⟩, ticking, aged⟩ := Library.bind_ok_inv aged
    cases Library.ok_inj aged
    exact (IpOwedQuiet.tick cut time ticking).kept.trans
      ((forgotten ticked).trans (tail (start := { ticked with ident4_wake := 0#u64 }) run))
  · cases Library.ok_inj aged
    exact tail (start := moved) run

/-- The clock the stack moves by itself, when a drain finds nothing to do. -/
theorem IpCallKeeps.pathMtuClock {now : U64} (run : Host.path_mtu_clock (ipMem R MB) ip.host now = ok after) :
    IpCallKeeps .pathMtuClock now ip { ip with host := after } :=
  IpOwedKept.path_mtu_clock (IpCallClock.cut now ip.host.now) (.inl rfl) run

end StackGlue.Poll
