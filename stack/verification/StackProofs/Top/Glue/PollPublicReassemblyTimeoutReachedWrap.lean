import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedExpire
import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedRows

/-! # IP's `wrap`, the call that writes an identification

A send without Don't Fragment writes one row of the identification table. It holds at least the
stored setting and at least 120 seconds, from the clock of the call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {R MB : Usize}

/-- A call that writes one row with the lifetime the setting gives. -/
theorem IpTimed.of_row {now lifetime : U64} {a b : StackEffect.StackIp R MB} {tuple : id4.Tuple} {id : U16}
    (setting : b.host.config.reassembly_timeout_ms = a.host.config.reassembly_timeout_ms)
    (clock : b.host.now = now) (slots : b.reasm.slots = a.reasm.slots)
    (life : max a.host.config.reassembly_timeout_ms.val 120000 ≤ lifetime.val)
    (take : id4.Identifications.take a.host.ident4 tuple now lifetime = ok (some id, b.host.ident4)) :
    IpTimed now a b := by
  intro early below
  obtain ⟨i, prior, row, read, written, sameTuple, last, used, hold, free⟩ := identification_take_row take
  have inside := (List.getElem?_eq_some_iff.mp read).1
  have wrote : b.host.ident4.entries.val[i.val]? = some row := by
    rw [written, List.getElem?_set_self inside]
  refine ⟨{ setting, clock := by rw [clock]; exact early, below := by rw [clock]; exact below
            slots := by rw [slots]; exact (SlotsKept.refl _).timed _ _ _
            rows := ?_, holds := ?_ }, by rw [clock]⟩
  · intro j got here live
    by_cases same : i.val = j
    · subst same
      rw [wrote] at here; cases here
      exact .inr ⟨by omega, by rw [last]; exact early, by rw [last, clock]⟩
    · rw [written, List.getElem?_set_ne same] at here
      exact .inl here
  · intro j got here live
    by_cases same : i.val = j
    · subst same
      rw [read] at here; cases here
      refine ⟨row, wrote, used, ?_⟩
      rw [clock]
      rcases free with empty | mine | ended
      · exact absurd empty live
      · by_cases late : ident4End prior ≤ now.val
        · exact .inl late
        · refine .inr ⟨by rw [sameTuple]; exact mine.symm, ?_⟩
          rw [ite_eq_left ⟨live, mine⟩] at hold
          have most : ident4End prior ≤ U64.max := Nat.min_le_right _ _
          show ident4End prior ≤ min (row.last_at.val + row.hold_for.val) U64.max
          rw [last]
          omega
      · exact .inl ended
    · exact ⟨got, by rw [written, List.getElem?_set_ne same]; exact here, live, .inr ⟨rfl, Nat.le_refl _⟩⟩

private theorem take_none {table after : id4.Identifications} {tuple : id4.Tuple} {now lifetime : U64}
    (ran : id4.Identifications.take table tuple now lifetime = ok (none, after)) : after = table := by
  unfold id4.Identifications.take at ran
  obtain ⟨r, _, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ => exact (Library.ok_pair_inj ran).2.symm
  | Ok _ =>
    iterate 3 pop ran
    pop2 ran
    iterate 2 pop ran
    cases (Library.ok_pair_inj ran).1

theorem ip_wrap_timed {s s' : StackEffect.StackIp R MB} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (h : (ipTakes R MB).LayerInst.wrap s now rq out = ok (s', out')) : IpTimed now s s' := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap (ipMem R MB) s now rq out = ok (s', out') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at h
  obtain ⟨now1, time, first⟩ := Library.bind_ok_inv h
  clear h
  obtain ⟨i, pick, next⟩ := Library.bind_ok_inv first
  clear first
  obtain ⟨⟨c, hops⟩, config, h⟩ := Library.bind_ok_inv next
  clear next
  simp only [Std.uncurry_apply_pair] at h
  have config : c = s.host.config := by split at config <;> exact (Library.ok_pair_inj config).1.symm
  subst config
  intro early below
  obtain rfl := call_time_of_lt below time
  obtain rfl : i = now1 := by
    split at pick
    · cases Library.ok_inj pick; rfl
    · rename_i order
      have order : ¬ s.host.now.val < now1.val := order
      cases Library.ok_inj pick
      exact UScalar.eq_of_val_eq (by omega)
  have at_ : HostTimed i s.host { s.host with now := i } := fun early _ => ⟨rfl, rfl, early, Nat.le_refl _⟩
  refine (?_ : IpTimed i s s') early below
  cases source : rq.source with
  | V4 _ =>
    rw [source] at h
    cases destination : rq.destination with
    | V6 _ => rw [destination] at h; cases (Library.ok_pair_inj h).1; exact .of_host at_ rfl
    | V4 _ =>
      rw [destination] at h; pop h; pop h
      obtain ⟨h1, cache, h⟩ := Library.bind_ok_inv h
      have kept : HostKept { s.host with now := i } h1 := by
        split at cache
        · unfold Host.cache_hop4 at cache
          pop2 cache; pop cache; pop cache
          split at cache
          · pop cache; cases Library.ok_inj cache; exact HostKept.refl _
          · cases Library.ok_inj cache; exact HostKept.refl _
        · cases Library.ok_inj cache; exact HostKept.refl _
      obtain ⟨df, -, h⟩ := Library.bind_ok_inv h
      cases df with
      | Set => pop2 h; cases (Library.ok_pair_inj h).1; exact .of_host (at_.trans kept.timed) rfl
      | Clear =>
        obtain ⟨lifetime, life, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨id, table⟩, take, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        obtain ⟨setting, sameTable, clock⟩ := kept
        rw [sameTable, clock] at take
        cases id with
        | none =>
          have same := take_none take
          have timed : HostTimed i s.host { h1 with ident4 := table } := fun early _ =>
            ⟨setting, same, by rw [clock]; exact early, by rw [clock]⟩
          pop h; split at h
          · cases (Library.ok_pair_inj h).1; exact .of_host timed rfl
          · pop h; cases (Library.ok_pair_inj h).1; exact .of_host timed rfl
        | some _ =>
          pop2 h
          cases (Library.ok_pair_inj h).1
          refine .of_row setting clock rfl ?_ take
          have setting : h1.config.reassembly_timeout_ms = s.host.config.reassembly_timeout_ms := setting
          unfold Host.identification_lifetime at life
          rw [← setting]
          split at life <;> rename_i longer <;> cases Library.ok_inj life
          · have : 120000 < h1.config.reassembly_timeout_ms.val := longer
            omega
          · have : ¬ 120000 < h1.config.reassembly_timeout_ms.val := longer
            show max _ 120000 ≤ 120000
            omega
  | V6 _ =>
    rw [source] at h
    cases destination : rq.destination with
    | V4 _ => rw [destination] at h; cases (Library.ok_pair_inj h).1; exact .of_host at_ rfl
    | V6 _ =>
      rw [destination] at h
      obtain ⟨h1, set, h⟩ := Library.bind_ok_inv h
      have first : HostTimed i s.host h1 := by
        split at set
        · exact at_.trans (host_set_now_timed set)
        · cases Library.ok_inj set; exact at_
      obtain ⟨⟨h2, _⟩, inner, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      cases (Library.ok_pair_inj h).1
      unfold wrap6 at inner
      pop inner; pop inner; pop inner; pop2 inner
      cases (Library.ok_pair_inj inner).1
      exact .of_host first rfl

end StackGlue.Poll
