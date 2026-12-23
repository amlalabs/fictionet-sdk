import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedExpire

/-! # A fragment, and the datagram it completes

`v4.fragment` opens a slot with the stored setting, `v6.gather` with sixty seconds. Both do it at
the clock IP has after the call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- What follows a tick at the time it read. -/
theorem host_tick_then {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {a b c : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now t : U64}
    (tick : Host.tick mem a now = ok (t, b)) (next : HostTimed t b c) : HostTimed now a c := by
  intro early below
  obtain ⟨first, read⟩ := host_tick_timed tick
  obtain rfl := read early below
  exact first.trans next early below

theorem v4_icmp_timed {R MB : Usize}
    {h h' : StackIpHost R MB} {now : U64}
    {arr : v4.Arrived} {d : Slice U8} {a}
    (hi : v4.icmp (ipMem R MB) h now arr d = ok (a, h')) : HostTimed now h h' := by
  have hSetOpt : ∀ {h0 h2 : StackIpHost R MB} {now1 : U64},
      (if h0.routes4_len != 0#usize then Host.set_now (ipMem R MB) h0 now1 else ok h0) = ok h2 →
      HostTimed now1 h0 h2 := by
    intro h0 h2 now1 hrun
    split at hrun
    · exact host_set_now_timed hrun
    · cases Library.ok_inj hrun; exact HostTimed.refl _
  unfold v4.icmp at hi
  obtain ⟨o, -, hi⟩ := Library.bind_ok_inv hi
  cases o with
  | none => cases (Library.ok_pair_inj hi).2; exact HostTimed.refl _
  | some _ =>
    iterate 2 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
    split at hi
    · obtain ⟨⟨_, h1⟩, ht, hi⟩ := Library.bind_ok_inv hi
      simp only [Std.uncurry_apply_pair] at hi
      have h1Same := (host_tick_timed ht).1
      split at hi
      · obtain ⟨_, hs, hi⟩ := Library.bind_ok_inv hi
        cases (Library.ok_pair_inj hi).2
        exact host_tick_then ht (host_set_now_timed hs)
      · cases (Library.ok_pair_inj hi).2; exact h1Same
    · obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
      split at hi
      · obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
        split at hi
        · split at hi
          · obtain ⟨_, hset, hi⟩ := Library.bind_ok_inv hi
            have h1Same := host_settle_owed_timed hset
            split at hi
            · cases (Library.ok_pair_inj hi).2; exact h1Same
            · obtain ⟨⟨_, _⟩, ht, hi⟩ := Library.bind_ok_inv hi
              simp only [Std.uncurry_apply_pair] at hi
              obtain ⟨_, hh3, hi⟩ := Library.bind_ok_inv hi
              iterate 6 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
              obtain ⟨_, hecho, hi⟩ := Library.bind_ok_inv hi
              cases (Library.ok_pair_inj hi).2
              exact h1Same.trans (host_tick_then ht ((hSetOpt hh3).trans (v4_echo_kept hecho).timed))
          · obtain ⟨⟨_, _⟩, ht, hi⟩ := Library.bind_ok_inv hi
            simp only [Std.uncurry_apply_pair] at hi
            have h1Same := (host_tick_timed ht).1
            obtain ⟨_, hh2, hi⟩ := Library.bind_ok_inv hi
            iterate 6 obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
            obtain ⟨_, hecho, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact host_tick_then ht ((hSetOpt hh2).trans (v4_echo_kept hecho).timed)
        · obtain ⟨⟨_, _⟩, ht, hi⟩ := Library.bind_ok_inv hi
          simp only [Std.uncurry_apply_pair] at hi
          have h1Same := (host_tick_timed ht).1
          split at hi
          · obtain ⟨_, hs, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact host_tick_then ht (host_set_now_timed hs)
          · cases (Library.ok_pair_inj hi).2; exact h1Same
      · split at hi
        · split at hi
          · obtain ⟨_, hset, hi⟩ := Library.bind_ok_inv hi
            have h1Same := host_settle_owed_timed hset
            split at hi
            · cases (Library.ok_pair_inj hi).2; exact h1Same
            · obtain ⟨⟨_, _⟩, ht, hi⟩ := Library.bind_ok_inv hi
              simp only [Std.uncurry_apply_pair] at hi
              obtain ⟨_, hh3, hi⟩ := Library.bind_ok_inv hi
              obtain ⟨_, hred, hi⟩ := Library.bind_ok_inv hi
              cases (Library.ok_pair_inj hi).2
              exact h1Same.trans (host_tick_then ht ((hSetOpt hh3).trans (v4_handle_redirect_kept hred).timed))
          · obtain ⟨⟨_, _⟩, ht, hi⟩ := Library.bind_ok_inv hi
            simp only [Std.uncurry_apply_pair] at hi
            have h1Same := (host_tick_timed ht).1
            obtain ⟨_, hh2, hi⟩ := Library.bind_ok_inv hi
            obtain ⟨_, hred, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact host_tick_then ht ((hSetOpt hh2).trans (v4_handle_redirect_kept hred).timed)
        · obtain ⟨⟨_, _⟩, ht, hi⟩ := Library.bind_ok_inv hi
          simp only [Std.uncurry_apply_pair] at hi
          have h1Same := (host_tick_timed ht).1
          obtain ⟨_, hh2, hi⟩ := Library.bind_ok_inv hi
          have h2Same := host_tick_then ht (hSetOpt hh2)
          split at hi
          · cases (Library.ok_pair_inj hi).2; exact h2Same
          · obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
            cases o1 <;> (cases (Library.ok_pair_inj hi).2; exact h2Same)

theorem v4_reassembled_timed {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {t now : U64} {at_ : Usize} {a}
    (used : SlotUsed ip.reasm.slots at_.val)
    (hr : v4.reassembled (ipMem R MB) ip now at_ = ok (a, ip')) :
    IpTimed t ip ip' := by
  unfold v4.reassembled at hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨_, _⟩, hunit, hr⟩ := Library.bind_ok_inv hr
  have unit := reassembly_unit_mut_slots hunit
  simp only [Std.uncurry_apply_pair] at hr
  iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨b, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  cases b with
  | false =>
    obtain ⟨_, hfree, hr⟩ := Library.bind_ok_inv hr
    cases (Library.ok_pair_inj hr).2
    exact .of_kept (HostTimed.refl _) (unit _ ▸ reassembly_free_slots hfree)
  | true =>
    iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    split at hr
    · obtain ⟨_, hhold, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2
      exact .of_kept (HostTimed.refl _) (unit _ ▸ reassembly_hold_slots (by rw [unit]; exact used) hhold)
    · obtain ⟨o1, -, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨h1, hh1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hfree, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2
      refine .of_kept (HostKept.timed ?_) (unit _ ▸ reassembly_free_slots hfree)
      cases o1 with
      | none => cases Library.ok_inj hh1; exact HostKept.refl _
      | some _ =>
        dsimp only at hh1
        rcases if_ok_split hh1 with hh1 | hh1
        · obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
          obtain ⟨b2, -, hh1⟩ := Library.bind_ok_inv hh1
          cases b2 with
          | true => cases Library.ok_inj hh1; exact HostKept.refl _
          | false =>
            iterate 2 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
            rcases if_ok_split hh1 with hh1 | hh1
            · iterate 2 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
              rcases if_ok_split hh1 with hh1 | hh1
              · iterate 6 obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
                exact v4_echo_kept hh1
              · rcases if_ok_split hh1 with hh1 | hh1
                · exact v4_handle_redirect_kept hh1
                · cases Library.ok_inj hh1; exact HostKept.refl _
            · cases Library.ok_inj hh1; exact HostKept.refl _
        · cases Library.ok_inj hh1; exact HostKept.refl _

theorem v6_reassembled_timed {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {t now : U64} {at_ : Usize} {a}
    (used : SlotUsed ip.reasm.slots at_.val)
    (hr : v6.reassembled (ipMem R MB) ip now at_ = ok (a, ip')) :
    IpTimed t ip ip' := by
  unfold v6.reassembled at hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨_, _⟩, hunit, hr⟩ := Library.bind_ok_inv hr
  have unit := reassembly_unit_mut_slots hunit
  simp only [Std.uncurry_apply_pair] at hr
  iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨b, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  simp only [Std.uncurry_apply_pair] at hr
  cases b with
  | false =>
    obtain ⟨_, hfree, hr⟩ := Library.bind_ok_inv hr
    cases (Library.ok_pair_inj hr).2
    exact .of_kept (HostTimed.refl _) (unit _ ▸ reassembly_free_slots hfree)
  | true =>
    iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    split at hr
    · obtain ⟨_, hhold, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2
      exact .of_kept (HostTimed.refl _) (unit _ ▸ reassembly_hold_slots (by rw [unit]; exact used) hhold)
    · obtain ⟨r1, -, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨h1, hh1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hfree, hr⟩ := Library.bind_ok_inv hr
      cases (Library.ok_pair_inj hr).2
      refine .of_kept (HostKept.timed ?_) (unit _ ▸ reassembly_free_slots hfree)
      cases r1 with
      | Ok hdec =>
        cases htail : hdec.tail with
        | Upper _ _ =>
          simp only [htail] at hh1
          split at hh1
          · exact v6_echo_whole_kept hh1
          · cases Library.ok_inj hh1; exact HostKept.refl _
        | Ipsec _ _ | NoNext _ | Fragment _ =>
          simp only [htail] at hh1; cases Library.ok_inj hh1; exact HostKept.refl _
      | Err _ =>
        obtain ⟨o1, -, hh1⟩ := Library.bind_ok_inv hh1
        cases o1 with
        | none => cases Library.ok_inj hh1; exact HostKept.refl _
        | some _ => exact v6_parameter_kept hh1

section Slot

variable {R MB : Usize}

/-- The part of both fragment calls from the slot on: `final` is what the table became by edits. -/
theorem fragment_slot_timed {ip ip1 : StackEffect.StackIp R MB} {now eff ms : U64} {key : reasm.Key}
    {i : Usize} {r : StackReasm R MB}
    (clock : (if now > ip.host.now then ok now else ok ip.host.now) = ok eff)
    (expired : IpTimed eff ip ip1)
    (timeout : ms = newSlotTimeout ip1.host.config.reassembly_timeout_ms key.version)
    (slot : v4.slot_for (ipMem R MB) ip1.reasm key eff ms = ok (i, r)) :
    (i = r.count → IpTimed now ip { ip1 with host := { ip1.host with now := eff }, reasm := r }) ∧
      (i ≠ r.count → SlotUsed r.slots i.val ∧ ∀ last : StackReasm R MB, SlotsKept r.slots last.slots →
        IpTimed now ip { ip1 with host := { ip1.host with now := eff }, reasm := last }) := by
  have same : ip.host.now.val ≤ now.val → eff = now := by
    intro early
    split at clock
    · cases Library.ok_inj clock; rfl
    · rename_i order
      have order : ¬ ip.host.now.val < now.val := order
      cases Library.ok_inj clock
      exact UScalar.eq_of_val_eq (by omega)
  constructor
  · intro none_ early below
    obtain rfl := same early
    exact expired.trans (.of_kept (fun early _ => ⟨rfl, rfl, early, Nat.le_refl _⟩)
      ((slot_for_timed (earliest := eff) (latest := eff) timeout (Nat.le_refl _) (Nat.le_refl _)
        slot).2.2 none_)) early below
  · intro got
    refine ⟨(slot_for_timed (earliest := eff) (latest := eff) timeout (Nat.le_refl _) (Nat.le_refl _)
      slot).2.1 got, fun last kept early below => ?_⟩
    obtain rfl := same early
    refine expired.trans (.of_slots (fun early _ => ⟨rfl, rfl, early, Nat.le_refl _⟩) ?_) early below
    intro early1 _
    exact (slot_for_timed timeout early1 (Nat.le_refl _) slot).1.then_kept kept

end Slot

theorem v4_fragment_timed {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {link : fictionet_interface_packets.LinkCast} {p : Slice U8} {a}
    (hf : v4.fragment (ipMem R MB) ip now link p = ok (a, ip')) :
    IpTimed now ip ip' := by
  unfold v4.fragment at hf
  obtain ⟨o, -, hf⟩ := Library.bind_ok_inv hf
  cases o with
  | none => cases (Library.ok_pair_inj hf).2; exact .refl _
  | some _ =>
    iterate 4 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
    rcases if_ok_split hf with hf | hf
    · cases (Library.ok_pair_inj hf).2; exact .refl _
    · rcases if_ok_split hf with hf | hf
      · cases (Library.ok_pair_inj hf).2; exact .refl _
      · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
        rcases if_ok_split hf with hf | hf
        · cases (Library.ok_pair_inj hf).2; exact .refl _
        · obtain ⟨eff, heff, hf⟩ := Library.bind_ok_inv hf
          iterate 4 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
          obtain ⟨_, hexp, hf⟩ := Library.bind_ok_inv hf
          obtain ⟨⟨_, _⟩, hslot, hf⟩ := Library.bind_ok_inv hf
          simp only [Std.uncurry_apply_pair] at hf
          obtain ⟨none_, some_⟩ := fragment_slot_timed heff (ip_expire_key_timed hexp) rfl hslot
          split at hf
          · rename_i full
            cases (Library.ok_pair_inj hf).2; exact none_ full
          · rename_i got
            obtain ⟨used, done⟩ := some_ got
            obtain ⟨⟨b1, _⟩, hends, hf⟩ := Library.bind_ok_inv hf
            have e1 := reassembly_ends_slots hends
            simp only [Std.uncurry_apply_pair] at hf
            cases b1 with
            | false =>
              obtain ⟨_, hfree, hf⟩ := Library.bind_ok_inv hf
              cases (Library.ok_pair_inj hf).2
              exact done _ (e1.kept.trans (reassembly_free_slots hfree))
            | true =>
              obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
              obtain ⟨⟨b2, _⟩, hecn, hf⟩ := Library.bind_ok_inv hf
              have e2 := e1.trans (reassembly_mark_ecn_slots hecn)
              simp only [Std.uncurry_apply_pair] at hf
              cases b2 with
              | false =>
                obtain ⟨_, hfree, hf⟩ := Library.bind_ok_inv hf
                cases (Library.ok_pair_inj hf).2
                exact done _ (e2.kept.trans (reassembly_free_slots hfree))
              | true =>
                obtain ⟨⟨_, _⟩, hplace, hf⟩ := Library.bind_ok_inv hf
                have e3 := e2.trans (reassembly_place_ipv4_slots hplace)
                simp only [Std.uncurry_apply_pair] at hf
                obtain ⟨b3, -, hf⟩ := Library.bind_ok_inv hf
                cases b3 with
                | true =>
                  obtain ⟨_, hfree, hf⟩ := Library.bind_ok_inv hf
                  cases (Library.ok_pair_inj hf).2
                  exact done _ (e3.kept.trans (reassembly_free_slots hfree))
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hf
                  rcases if_ok_split hf with hf | hf
                  · iterate 2 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                    rcases if_ok_split hf with hf | hf
                    · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      obtain ⟨_, hkeep, hf⟩ := Library.bind_ok_inv hf
                      obtain ⟨⟨_, _⟩, htaken, hf⟩ := Library.bind_ok_inv hf
                      simp only [Std.uncurry_apply_pair] at hf
                      obtain ⟨⟨_, _⟩, hindex, hf⟩ := Library.bind_ok_inv hf
                      simp only [Std.uncurry_apply_pair] at hf
                      have wrote := slot_written htaken hindex
                      have e4 := fun new same phase => (e3.trans (reassembly_keep_headers_slots hkeep)).trans
                        (slotsEdited_of_set wrote.1 (wrote.2 new) same phase)
                      have k4 := fun new same phase => (e4 new same phase).kept
                      have u4 := fun new same phase => (e4 new same phase).used _ used
                      obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      obtain ⟨⟨_, _⟩, -, hf⟩ := Library.bind_ok_inv hf
                      simp only [Std.uncurry_apply_pair] at hf
                      iterate 3 obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      rcases if_ok_split hf with hf | hf
                      · refine .trans ?_ (v4_reassembled_timed ?_ hf)
                        · exact done _ (k4 _ ⟨rfl, rfl, rfl, rfl⟩ rfl)
                        · exact u4 _ ⟨rfl, rfl, rfl, rfl⟩ rfl
                      · cases (Library.ok_pair_inj hf).2; exact done _ (k4 _ ⟨rfl, rfl, rfl, rfl⟩ rfl)
                    · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                      rcases if_ok_split hf with hf | hf
                      · exact (done _ e3.kept).trans (v4_reassembled_timed (e3.used _ used) hf)
                      · cases (Library.ok_pair_inj hf).2; exact done _ e3.kept
                  · obtain ⟨_, -, hf⟩ := Library.bind_ok_inv hf
                    rcases if_ok_split hf with hf | hf
                    · exact (done _ e3.kept).trans (v4_reassembled_timed (e3.used _ used) hf)
                    · cases (Library.ok_pair_inj hf).2; exact done _ e3.kept

theorem v6_gather_timed {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {p : Slice U8}
    {pkt : fictionet_proto_ip.ipv6.Packet} {at_f : Usize} {a}
    (hg : v6.gather (ipMem R MB) ip now cast p pkt at_f = ok (a, ip')) :
    IpTimed now ip ip' := by
  unfold v6.gather at hg
  obtain ⟨o, -, hg⟩ := Library.bind_ok_inv hg
  cases o with
  | none => cases (Library.ok_pair_inj hg).2; exact .refl _
  | some _ =>
    iterate 5 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
    rcases if_ok_split hg with hg | hg
    · cases (Library.ok_pair_inj hg).2; exact .refl _
    · rcases if_ok_split hg with hg | hg
      · cases (Library.ok_pair_inj hg).2; exact .refl _
      · rcases if_ok_split hg with hg | hg
        · cases (Library.ok_pair_inj hg).2; exact .refl _
        · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
          rcases if_ok_split hg with hg | hg
          · cases (Library.ok_pair_inj hg).2; exact .refl _
          · obtain ⟨eff, heff, hg⟩ := Library.bind_ok_inv hg
            obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
            obtain ⟨_, hexp, hg⟩ := Library.bind_ok_inv hg
            obtain ⟨⟨_, _⟩, hslot, hg⟩ := Library.bind_ok_inv hg
            simp only [Std.uncurry_apply_pair] at hg
            obtain ⟨none_, some_⟩ := fragment_slot_timed heff (ip_expire_key_timed hexp) rfl hslot
            split at hg
            · rename_i full
              cases (Library.ok_pair_inj hg).2; exact none_ full
            · rename_i got
              obtain ⟨used, done⟩ := some_ got
              obtain ⟨⟨_, _⟩, hplace, hg⟩ := Library.bind_ok_inv hg
              have e1 := reassembly_place_slots hplace
              simp only [Std.uncurry_apply_pair] at hg
              obtain ⟨b1, -, hg⟩ := Library.bind_ok_inv hg
              cases b1 with
              | true =>
                obtain ⟨_, habandon, hg⟩ := Library.bind_ok_inv hg
                cases (Library.ok_pair_inj hg).2
                exact done _ (e1.kept.trans (reassembly_abandon_slots (e1.used _ used) habandon))
              | false =>
                obtain ⟨⟨b2, _⟩, hends, hg⟩ := Library.bind_ok_inv hg
                have e2 := e1.trans (reassembly_ends_slots hends)
                simp only [Std.uncurry_apply_pair] at hg
                cases b2 with
                | false =>
                  obtain ⟨_, hfree, hg⟩ := Library.bind_ok_inv hg
                  cases (Library.ok_pair_inj hg).2
                  exact done _ (e2.kept.trans (reassembly_free_slots hfree))
                | true =>
                  obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                  obtain ⟨⟨b3, _⟩, hecn, hg⟩ := Library.bind_ok_inv hg
                  have e3 := e2.trans (reassembly_mark_ecn_slots hecn)
                  simp only [Std.uncurry_apply_pair] at hg
                  cases b3 with
                  | false =>
                    obtain ⟨_, hfree, hg⟩ := Library.bind_ok_inv hg
                    cases (Library.ok_pair_inj hg).2
                    exact done _ (e3.kept.trans (reassembly_free_slots hfree))
                  | true =>
                    simp only [↓reduceIte] at hg
                    rcases if_ok_split hg with hg | hg
                    · iterate 2 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                      rcases if_ok_split hg with hg | hg
                      · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        obtain ⟨_, hkeep, hg⟩ := Library.bind_ok_inv hg
                        obtain ⟨⟨_, _⟩, htaken, hg⟩ := Library.bind_ok_inv hg
                        simp only [Std.uncurry_apply_pair] at hg
                        obtain ⟨⟨_, _⟩, hindex, hg⟩ := Library.bind_ok_inv hg
                        simp only [Std.uncurry_apply_pair] at hg
                        obtain ⟨⟨_, _⟩, -, hg⟩ := Library.bind_ok_inv hg
                        simp only [Std.uncurry_apply_pair] at hg
                        have wrote := slot_written htaken hindex
                        have e4 := fun new same phase => (e3.trans (reassembly_keep_headers_slots hkeep)).trans
                          (slotsEdited_of_set wrote.1 (wrote.2 new) same phase)
                        have k4 := fun new same phase => (e4 new same phase).kept
                        have u4 := fun new same phase => (e4 new same phase).used _ used
                        iterate 3 obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        rcases if_ok_split hg with hg | hg
                        · refine .trans ?_ (v6_reassembled_timed ?_ hg)
                          · exact done _ (k4 _ ⟨rfl, rfl, rfl, rfl⟩ rfl)
                          · exact u4 _ ⟨rfl, rfl, rfl, rfl⟩ rfl
                        · cases (Library.ok_pair_inj hg).2; exact done _ (k4 _ ⟨rfl, rfl, rfl, rfl⟩ rfl)
                      · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                        rcases if_ok_split hg with hg | hg
                        · exact (done _ e3.kept).trans (v6_reassembled_timed (e3.used _ used) hg)
                        · cases (Library.ok_pair_inj hg).2; exact done _ e3.kept
                    · obtain ⟨_, -, hg⟩ := Library.bind_ok_inv hg
                      rcases if_ok_split hg with hg | hg
                      · exact (done _ e3.kept).trans (v6_reassembled_timed (e3.used _ used) hg)
                      · cases (Library.ok_pair_inj hg).2; exact done _ e3.kept

end StackGlue.Poll
