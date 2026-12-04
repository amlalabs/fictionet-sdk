import DnsEngine.Lemmas.Responder.Lookup.Frame.Stage

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderLookupFrame
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

/-- `add_once` adds a zone row to the answer unless it is there. -/
theorem add_once_loop_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (d : Usize)
    (row : responder.RecordRow) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) :
    ∀ m (n : Usize) r s' rp', rp.answers.val - n.val ≤ m →
      responder.resolve.Server.add_once_loop MI s rp d row n = ok (r, s', rp') → Moves MI k s rp s' rp' := by
  intro m
  induction m with
  | zero =>
    intro n r s' rp' hn h
    rw [responder.resolve.Server.add_once_loop] at h
    simp only [lt_false (by omega : rp.answers.val ≤ n.val), ↓reduceIte] at h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hm1, -⟩ := add_moves MI hlaw s rp _ d _ k hk L hL h1
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, -, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hm1
    · obtain ⟨r2, -, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hm1
  | succ m ih =>
    intro n r s' rp' hn h
    rw [responder.resolve.Server.add_once_loop] at h
    split at h
    · obtain ⟨r1, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact Moves.refl MI s rp hk
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have := add_one_val hn1
        exact ih n1 r s' rp' (by omega) h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨hm1, -⟩ := add_moves MI hlaw s rp _ d _ k hk L hL h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hm1
      · obtain ⟨r2, -, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hm1

theorem add_once_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (d : Usize)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.add_once MI s rp d = ok (r, s', rp')) : Moves MI k s rp s' rp' := by
  unfold responder.resolve.Server.add_once at h
  obtain ⟨row, -, h⟩ := bind_eq_ok h
  exact add_once_loop_moves MI hlaw k L s rp d row hk hL _ 0#usize r s' rp' le_rfl h

/-- `dname`: the DNAME, the CNAME made from it and the name it leads to,
staged inside the stage; or YXDOMAIN, or `Full`. -/
theorem dname_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (d at_ len : Usize)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  unfold responder.resolve.Server.dname at h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  have hm1 := add_once_moves MI hlaw k L s rp d hk hL h1
  have hL1 := hm1.keeps.stageLen hL hlaw
  simp only [uncurry_apply_pair] at h
  obtain ⟨cf, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨row, -, h⟩ := bind_eq_ok h
    obtain ⟨st, -, h⟩ := bind_eq_ok h
    obtain ⟨oc, -, h⟩ := bind_eq_ok h
    obtain ⟨above, -, h⟩ := bind_eq_ok h
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨i1, -, h⟩ := bind_eq_ok h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    obtain ⟨pre, -, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    have hi3v := DnsResponderStore.add_val hi3
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨{
        keeps := hm1.keeps,
        staged := hm1.staged,
        qname_len := hm1.qname_len,
        echo := hm1.echo,
        qtype := hm1.qtype,
        qclass := hm1.qclass,
        opt := hm1.opt,
        room := hm1.room }, stepIn_done L⟩
    · rename_i hg3
      have hi3le : i3.val ≤ 255 := by
        simp only [responder.names.NAME_MAX, gt_iff_lt, not_lt] at hg3; scalar_tac
      obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
      obtain ⟨hm2, ho2, hn2⟩ := stage_again_moves MI hlaw s1 rp1 at_ pre k hm1.staged L hL1 h2
      have hL2 := hm2.keeps.stageLen hL1 hlaw
      simp only [uncurry_apply_pair] at h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1.trans hm2, stepIn_err L _⟩
      · rename_i nm
        obtain ⟨⟨o3, s3, rp3⟩, h3, h⟩ := bind_eq_ok h
        obtain ⟨hm3, ho3, hn3⟩ := stage_octets_moves MI hlaw s2 rp2 _ _ k hm2.staged L hL2 h3
        simp only [uncurry_apply_pair] at h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨(hm1.trans hm2).trans hm3, stepIn_err L _⟩
        · rename_i hnone
          obtain ⟨a3, rfl⟩ : ∃ a3, o3 = some a3 := by
            cases o3 with
            | none => exact absurd rfl hnone
            | some a3 => exact ⟨a3, rfl⟩
          obtain ⟨e2, e2s, e2L⟩ := ho2 nm rfl
          obtain ⟨e3, e3s, e3L⟩ := ho3 a3 rfl
          obtain ⟨i4, -, h⟩ := bind_eq_ok h
          obtain ⟨i5, -, h⟩ := bind_eq_ok h
          obtain ⟨i6, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨r4, s4, rp4⟩, h4, h⟩ := bind_eq_ok h
          have hm4 := push_moves MI hlaw s3 rp3 _ _ k hm3.staged h4
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf1, -, h⟩ := bind_eq_ok h
          split at h
          · split at h
            · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨((hm1.trans hm2).trans hm3).trans hm4, stepIn_done L⟩
            · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              refine ⟨((hm1.trans hm2).trans hm3).trans hm4, fun a l hal => ?_⟩
              rcases hal with hal | hal
              · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
                obtain ⟨rfl, rfl⟩ := hal
                rw [e3] at e3L
                exact ⟨by omega, by omega⟩
              · cases hal
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨((hm1.trans hm2).trans hm3).trans hm4, stepIn_res hr2⟩
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hm1, stepIn_res hr2⟩

theorem node_loop0_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (z at_ : Usize) (qtype : U16) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → k ≤ rp.staged.val → StageLen MI s L →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      Moves MI k s rp s' rp' ∧ StepIn L r := by
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hk hL h
    rw [responder.resolve.Server.node_loop0] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hm1 := negative_moves MI hlaw s rp z _ k hk L hL h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_done L⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_res hr2⟩
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hm1 := additional_moves MI hlaw k L s rp hk hL h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_done L⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_res hr2⟩
  | succ n ih =>
    intro s rp added i r s' rp' hn hk hL h
    rw [responder.resolve.Server.node_loop0] at h
    split at h
    · obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, -⟩ := add_moves MI hlaw s rp _ i _ k hk L hL h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, -, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨hm2, hs2⟩ := ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) hm1.staged
                (hm1.keeps.stageLen hL hlaw) h
              exact ⟨hm1.trans hm2, hs2⟩
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hm1, stepIn_res hr2⟩
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            have hm1 := add_once_moves MI hlaw k L s rp i hk hL h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, -, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨hm2, hs2⟩ := ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) hm1.staged
                (hm1.keeps.stageLen hL hlaw) h
              exact ⟨hm1.trans hm2, hs2⟩
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hm1, stepIn_res hr2⟩
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp added i1 r s' rp' (by omega) hk hL h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hk hL h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hm1 := negative_moves MI hlaw s rp z _ k hk L hL h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, -, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_done L⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_res hr2⟩
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hm1 := additional_moves MI hlaw k L s rp hk hL h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, -, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_done L⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_res hr2⟩

theorem node_loop1_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (z at_ : Usize) (qtype : U16) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → k ≤ rp.staged.val → StageLen MI s L →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      Moves MI k s rp s' rp' ∧ StepIn L r := by
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hk hL h
    rw [responder.resolve.Server.node_loop1] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hm1 := negative_moves MI hlaw s rp z _ k hk L hL h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_done L⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_res hr2⟩
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hm1 := additional_moves MI hlaw k L s rp hk hL h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_done L⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_res hr2⟩
  | succ n ih =>
    intro s rp added i r s' rp' hn hk hL h
    rw [responder.resolve.Server.node_loop1] at h
    split at h
    · obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, -⟩ := add_moves MI hlaw s rp _ i _ k hk L hL h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, -, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨hm2, hs2⟩ := ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) hm1.staged
                (hm1.keeps.stageLen hL hlaw) h
              exact ⟨hm1.trans hm2, hs2⟩
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hm1, stepIn_res hr2⟩
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            have hm1 := add_once_moves MI hlaw k L s rp i hk hL h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, -, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨hm2, hs2⟩ := ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) hm1.staged
                (hm1.keeps.stageLen hL hlaw) h
              exact ⟨hm1.trans hm2, hs2⟩
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hm1, stepIn_res hr2⟩
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp added i1 r s' rp' (by omega) hk hL h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hk hL h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hm1 := negative_moves MI hlaw s rp z _ k hk L hL h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, -, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_done L⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_res hr2⟩
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hm1 := additional_moves MI hlaw k L s rp hk hL h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, -, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_done L⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_res hr2⟩


theorem done_or_res {MI : responder.Memory M Z R B O S X} {k L : Nat} {s s1 s' : responder.Server M Z R B O S X}
    {rp rp1 rp' : responder.write.Reply} {r1 : core.result.Result Unit responder.resolve.Full}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    (hm1 : Moves MI k s rp s1 rp1)
    (h : (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok responder.resolve.Step.Done, s1, rp1)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          responder.resolve.Step (core.convert.FromSame responder.resolve.Full) residual
        ok (r2, s1, rp1)) = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  obtain ⟨cf, -, h⟩ := bind_eq_ok h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hm1, stepIn_done L⟩
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hm1, stepIn_res hr2⟩

/-- `wildcard`: the rows of the wildcard with the name as owner; the CNAME's
target it goes on to follow lies inside the stage. -/
theorem wildcard_loop_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (z at_ len star : Usize) (qtype : U16) (cname : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → k ≤ rp.staged.val → StageLen MI s L → RowsShort MI s →
      (∀ a l, next = some (a, l) → a.val + l.val ≤ L ∧ l.val ≤ 65535) →
      responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i = ok (r, s', rp') →
      Moves MI k s rp s' rp' ∧ StepIn L r := by
  intro n
  induction n with
  | zero =>
    intro s rp next added i r s' rp' hn hk hL hrd hnx h
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hm1 := negative_moves MI hlaw s rp z _ k hk L hL h1
        simp only [uncurry_apply_pair] at h
        exact done_or_res hm1 h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hm1 := additional_moves MI hlaw k L s rp hk hL h1
        simp only [uncurry_apply_pair] at h
        exact done_or_res hm1 h
    · rename_i p hp
      obtain ⟨a, l⟩ := hp
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨Moves.refl MI s rp hk, fun a' l' hal => ?_⟩
      rcases hal with hal | hal
      · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
        obtain ⟨rfl, rfl⟩ := hal
        exact hnx a l rfl
      · cases hal
  | succ n ih =>
    intro s rp next added i r s' rp' hn hk hL hrd hnx h
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    split at h
    · rename_i hil
      have hil' : i.val < s.records_len.val := by scalar_tac
      obtain ⟨row, hrow, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hm1, hb1⟩ := add_moves MI hlaw s rp _ i _ k hk L hL h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rename_i val
            have hr1 := branch_cont hcf
            obtain ⟨a1, -, h⟩ := bind_eq_ok h
            obtain ⟨next1, hnext1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            have hnx1 : ∀ a l, next1 = some (a, l) → a.val + l.val ≤ L ∧ l.val ≤ 65535 := by
              intro a l ha
              split at hnext1
              · rw [ok.injEq] at hnext1; subst hnext1
                simp only [Option.some.injEq, Prod.mk.injEq] at ha
                obtain ⟨rfl, rfl⟩ := ha
                exact ⟨hb1 row hrow val hr1, hrd i row hil' hrow⟩
              · rw [ok.injEq] at hnext1; subst hnext1; exact hnx a l ha
            obtain ⟨hm2, hs2⟩ := ih s1 rp1 next1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
              hm1.staged (hm1.keeps.stageLen hL hlaw) (hm1.keeps.rowsShort hrd) hnx1 h
            exact ⟨hm1.trans hm2, hs2⟩
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨hm1, stepIn_res hr2⟩
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp next added i1 r s' rp' (by omega) hk hL hrd hnx h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp next added i1 r s' rp' (by omega) hk hL hrd hnx h
    · split at h
      · split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          have hm1 := negative_moves MI hlaw s rp z _ k hk L hL h1
          simp only [uncurry_apply_pair] at h
          exact done_or_res hm1 h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          have hm1 := additional_moves MI hlaw k L s rp hk hL h1
          simp only [uncurry_apply_pair] at h
          exact done_or_res hm1 h
      · rename_i hp p
        obtain ⟨a, l⟩ := p
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨Moves.refl MI s rp hk, fun a' l' hal => ?_⟩
        rcases hal with hal | hal
        · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
          obtain ⟨rfl, rfl⟩ := hal
          exact hnx a l rfl
        · cases hal

/-- `nxdomain`: NXDOMAIN with the SOA, or the name handed back as missing. -/
theorem nxdomain_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z at_ len : Usize)
    (ask : responder.Ask) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hin : at_.val + len.val ≤ L ∧ len.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  unfold responder.resolve.Server.nxdomain at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    have hm1 := negative_moves MI hlaw s { rp with blocked := true } z _ k hk L hL h1
    simp only [uncurry_apply_pair] at h
    exact done_or_res {
      keeps := hm1.keeps,
      staged := hm1.staged,
      qname_len := hm1.qname_len,
      echo := hm1.echo,
      qtype := hm1.qtype,
      qclass := hm1.qclass,
      opt := hm1.opt,
      room := hm1.room } h
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨Moves.refl MI s rp hk, fun a l hal => ?_⟩
      rcases hal with hal | hal
      · cases hal
      · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Missing.injEq] at hal
        obtain ⟨rfl, rfl⟩ := hal
        exact hin
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hm1 := negative_moves MI hlaw s rp z _ k hk L hL h1
      simp only [uncurry_apply_pair] at h
      exact done_or_res hm1 h

/-- `closest`: the wildcard at the closest encloser, or NXDOMAIN. -/
theorem closest_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z : Usize)
    (nm : Usize × Usize) (ancestor : Usize) (ask : responder.Ask) (hk : k ≤ rp.staged.val)
    (hL : StageLen MI s L) (hrd : RowsShort MI s) (hin : nm.1.val + nm.2.val ≤ L ∧ nm.2.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.closest MI s rp z nm ancestor ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  obtain ⟨at_, len⟩ := nm
  unfold responder.resolve.Server.closest at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨rest, -, h⟩ := bind_eq_ok h
  obtain ⟨x, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨o1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  obtain ⟨hm1, -, -⟩ := stage_len_moves MI hlaw s rp x _ _ k hk L hL h1
  have hL1 := hm1.keeps.stageLen hL hlaw
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hm1, stepIn_err L _⟩
  · obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw s1 rp1 _ _ k hm1.staged L hL1 h2
    have hL2 := hm2.keeps.stageLen hL1 hlaw
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hm1.trans hm2, stepIn_err L _⟩
    · obtain ⟨st2, -, h⟩ := bind_eq_ok h
      obtain ⟨b2, -, h⟩ := bind_eq_ok h
      split at h
      · unfold responder.resolve.Server.wildcard at h
        obtain ⟨bb, -, h⟩ := bind_eq_ok h
        obtain ⟨hm3, hs3⟩ := wildcard_loop_moves MI hlaw k L z at_ len rp.staged rp2.qtype _ _ s2 rp2 none 0#i32
          0#usize r s' rp' le_rfl hm2.staged hL2 ((hm1.trans hm2).keeps.rowsShort hrd) (fun _ _ h => by cases h) h
        exact ⟨(hm1.trans hm2).trans hm3, hs3⟩
      · have hm2' : Moves MI k s rp s2 { rp2 with staged := rp.staged } :=
          {
            keeps := (hm1.trans hm2).keeps,
            staged := hk,
            qname_len := (hm1.trans hm2).qname_len,
            echo := (hm1.trans hm2).echo,
            qtype := (hm1.trans hm2).qtype,
            qclass := (hm1.trans hm2).qclass,
            opt := (hm1.trans hm2).opt,
            room := (hm1.trans hm2).room }
        obtain ⟨hm3, hs3⟩ := nxdomain_moves MI hlaw k L s2 { rp2 with staged := rp.staged } z at_ len ask hk
          hL2 hin h
        exact ⟨hm2'.trans hm3, hs3⟩

/-- `absent`: the closest encloser's wildcard, or NXDOMAIN. -/
theorem absent_loop_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (z at_ len : Usize) (ask : responder.Ask)
    (stage : Slice U8) (labels : Usize) (hL : StageLen MI s L) (hrd : RowsShort MI s)
    (hin : at_.val + len.val ≤ L ∧ len.val ≤ 65535) :
    ∀ m (rp : responder.write.Reply) (j : Usize) r s' rp', labels.val + 1 - j.val ≤ m →
      k ≤ rp.staged.val →
      responder.resolve.Server.absent_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
        s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections
        s.scratch rp z at_ len ask stage labels j = ok (r, s', rp') →
      Moves MI k s rp s' rp' ∧ StepIn L r := by
  intro m
  induction m with
  | zero =>
    intro rp j r s' rp' hn hk h
    rw [responder.resolve.Server.absent_loop] at h
    have : ¬ j ≤ labels := by scalar_tac
    simp only [this, ↓reduceIte] at h
    exact nxdomain_moves MI hlaw k L s rp z at_ len ask hk hL hin h
  | succ m ih =>
    intro rp j r s' rp' hn hk h
    rw [responder.resolve.Server.absent_loop] at h
    split at h
    · obtain ⟨anc, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · exact closest_moves MI hlaw k L s rp z (at_, len) anc ask hk hL hrd hin h
      · obtain ⟨j1, hj1, h⟩ := bind_eq_ok h
        have := add_one_val hj1
        exact ih rp j1 r s' rp' (by omega) hk h
    · exact nxdomain_moves MI hlaw k L s rp z at_ len ask hk hL hin h

theorem absent_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z at_ len : Usize)
    (ask : responder.Ask) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hrd : RowsShort MI s)
    (hin : at_.val + len.val ≤ L ∧ len.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  unfold responder.resolve.Server.absent at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨labels, -, h⟩ := bind_eq_ok h
  exact absent_loop_moves MI hlaw k L s z at_ len ask st labels hL hrd hin _ rp 1#usize r s' rp' le_rfl hk h

/-- `node`: the name's CNAME, whose target lies inside the stage; or the
rows the QTYPE selects, or NODATA. -/
theorem first_at_lt (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize)
    (x : Slice U8) (a : Usize) (kind : Option U16) :
    ∀ n (i c : Usize), s.records_len.val - i.val ≤ n →
      responder.store.Server.first_at_loop MI s z x a kind i = ok (some c) → c.val < s.records_len.val := by
  intro n
  induction n with
  | zero =>
    intro i c hn h
    rw [responder.store.Server.first_at_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    simp at h
  | succ n ih =>
    intro i c hn h
    rw [responder.store.Server.first_at_loop] at h
    split at h
    · rename_i hil
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨ko, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · simp only [ok.injEq, Option.some.injEq] at h; subst h; scalar_tac
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih i1 c (by omega) h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih i1 c (by omega) h
    · simp at h

theorem node_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z at_ len : Usize)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hrd : RowsShort MI s)
    {r s' rp'} (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  unfold responder.resolve.Server.node at h
  obtain ⟨bb, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨st, -, h⟩ := bind_eq_ok h
    obtain ⟨o, hfa, h⟩ := bind_eq_ok h
    split at h
    · exact node_loop0_moves MI hlaw k L z at_ _ _ _ s rp 0#i32 0#usize r s' rp' le_rfl hk hL h
    · rename_i c
      have hcl : c.val < s.records_len.val := by
        unfold responder.store.Server.first_at at hfa
        exact first_at_lt MI s z _ _ _ _ 0#usize c le_rfl hfa
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨hm1, hb1⟩ := add_moves MI hlaw s rp _ c _ k hk L hL h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        have hr1 := branch_cont hcf
        obtain ⟨row, hrow, h⟩ := bind_eq_ok h
        rw [hm1.keeps.record] at hrow
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨hm1, fun a l hal => ?_⟩
        rcases hal with hal | hal
        · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
          obtain ⟨rfl, rfl⟩ := hal
          exact ⟨hb1 row hrow val hr1, hrd c row hcl hrow⟩
        · cases hal
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_res hr2⟩
  · exact node_loop1_moves MI hlaw k L z at_ _ _ _ s rp 0#i32 0#usize r s' rp' le_rfl hk hL h


theorem moves_aa {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {b : Bool} (h : Moves MI k s { rp with aa := b } s' rp') :
    Moves MI k s rp s' rp' :=
  {
    keeps := h.keeps,
    staged := h.staged,
    qname_len := h.qname_len,
    echo := h.echo,
    qtype := h.qtype,
    qclass := h.qclass,
    opt := h.opt,
    room := h.room }

/-- One name of the answer: what `one_name` keeps, and the name it goes on
to follow or hands back lies inside the stage. -/
theorem one_name_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize)
    (first : Bool) (ask : responder.Ask) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L)
    (hrd : RowsShort MI s) (hin : at_.val + len.val ≤ L ∧ len.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  unfold responder.resolve.Server.one_name at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨{
      keeps := Keeps.refl MI k s,
      staged := hk,
      qname_len := rfl,
      echo := rfl,
      qtype := rfl,
      qclass := rfl,
      opt := rfl,
      room := id }, stepIn_done L⟩
  · obtain ⟨st, -, h⟩ := bind_eq_ok h
    obtain ⟨zone, -, h⟩ := bind_eq_ok h
    split at h
    · split at h
      · obtain ⟨⟨s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        unfold responder.resolve.Server.outside at h1
        obtain ⟨st1, -, h1⟩ := bind_eq_ok h1
        obtain ⟨b1, -, h1⟩ := bind_eq_ok h1
        simp only [uncurry_apply_pair] at h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        split at h1 <;>
        · rw [ok.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact ⟨{
            keeps := Keeps.refl MI k s,
            staged := hk,
            qname_len := rfl,
            echo := rfl,
            qtype := rfl,
            qclass := rfl,
            opt := rfl,
            room := id }, stepIn_done L⟩
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨Moves.refl MI s rp hk, stepIn_done L⟩
    · obtain ⟨z, -, h⟩ := bind_eq_ok h
      obtain ⟨o, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨b1, -, h⟩ := bind_eq_ok h
        obtain ⟨b2, -, h⟩ := bind_eq_ok h
        split at h
        · have := node_moves MI hlaw k L s { rp with aa := b1 } z at_ len hk hL hrd h
          exact ⟨moves_aa this.1, this.2⟩
        · obtain ⟨b3, -, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            have hm1 := moves_aa (negative_moves MI hlaw s { rp with aa := b1 } z _ k hk L hL h1)
            simp only [uncurry_apply_pair] at h
            exact done_or_res hm1 h
          · obtain ⟨o1, -, h⟩ := bind_eq_ok h
            split at h
            · have := absent_moves MI hlaw k L s { rp with aa := b1 } z at_ len ask hk hL hrd hin h
              exact ⟨moves_aa this.1, this.2⟩
            · have := dname_moves MI hlaw k L s { rp with aa := b1 } _ at_ len hk hL h
              exact ⟨moves_aa this.1, this.2⟩
      · obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨b2, -, h⟩ := bind_eq_ok h
          have := node_moves MI hlaw k L s { rp with aa := b2 } z at_ len hk hL hrd h
          exact ⟨moves_aa this.1, this.2⟩
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          have hm1 := referral_moves MI hlaw k L s rp z _ hk hL h1
          simp only [uncurry_apply_pair] at h
          exact done_or_res hm1 h

/-- The loop of `follow`. -/
theorem follow_loop_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (ask : responder.Ask) (turns : Usize) :
    ∀ m (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) (first : Bool)
      (turn : Usize) r s' rp', turns.val - turn.val ≤ m → k ≤ rp.staged.val → StageLen MI s L →
      RowsShort MI s → at_.val + len.val ≤ L ∧ len.val ≤ 65535 →
      responder.resolve.Server.follow_loop MI s rp ask at_ len first turns turn = ok (r, s', rp') →
      Moves MI k s rp s' rp' ∧ StepIn L r ∧ ∀ a l, r ≠ .Ok (.Next a l) := by
  intro m
  induction m with
  | zero =>
    intro s rp at_ len first turn r s' rp' hn hk hL hrd hin h
    rw [responder.resolve.Server.follow_loop] at h
    simp only [lt_false (by omega : turns.val ≤ turn.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨Moves.refl MI s rp hk, stepIn_err L _, fun _ _ h => by cases h⟩
  | succ m ih =>
    intro s rp at_ len first turn r s' rp' hn hk hL hrd hin h
    rw [responder.resolve.Server.follow_loop] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨hm1, hs1⟩ := one_name_moves MI hlaw k L s rp at_ len first ask hk hL hrd hin h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        have hr1 := branch_cont hcf
        split at h
        · rename_i nx nl
          obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
          have := add_one_val ht1
          obtain ⟨hm2, hs2, hn2⟩ := ih s1 rp1 nx nl false t1 r s' rp' (by omega) hm1.staged
            (hm1.keeps.stageLen hL hlaw) (hm1.keeps.rowsShort hrd) (hs1 nx nl (Or.inl (by rw [hr1]))) h
          exact ⟨hm1.trans hm2, hs2, hn2⟩
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_done L, fun _ _ h => by cases h⟩
        · rename_i ma ml
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [← hr1]
          exact ⟨hm1, hs1, fun _ _ h => by rw [hr1] at h; cases h⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        exact ⟨hm1, stepIn_err L e, fun _ _ h => by cases h⟩
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨Moves.refl MI s rp hk, stepIn_err L _, fun _ _ h => by cases h⟩

/-- `Server::follow`, the zone lookup, keeps the server but the stage and
sections arenas (their lengths and the stage's first `k` octets too, for any
`k` up to the octets staged), keeps the reply's question and OPT and stages
at least `k` octets; a name it hands back as missing lies inside the
stage. -/
theorem follow_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (ask : responder.Ask)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hrd : RowsShort MI s)
    (hin : rp.qname_len.val ≤ L ∧ rp.qname_len.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.follow MI s rp ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r ∧ ∀ a l, r ≠ .Ok (.Next a l) := by
  unfold responder.resolve.Server.follow at h
  obtain ⟨sec, -, h⟩ := bind_eq_ok h
  obtain ⟨turns, -, h⟩ := bind_eq_ok h
  exact follow_loop_moves MI hlaw k L ask turns _ s rp 0#usize rp.qname_len true 0#usize r s' rp' le_rfl hk hL
    hrd (by simpa using hin) h

end DnsResponderLookupFrame
