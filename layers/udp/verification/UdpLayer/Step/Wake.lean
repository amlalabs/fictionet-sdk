import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Rfc.SendQueue

/-! # Wake

`wake_sim`: `Layer.wake` always returns in a `Sim` state: `U64.MAX` exactly
when no sends are queued, and `U64.MAX - 1` when every non-empty send queue
is deferred. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Row `i`, one of the first `n` of the rows `t`, holds `sock`, whose send
queue is not empty. -/
structure BusyRow (t : R) (n i : Usize) (sock : Socket M P) : Prop where
  /-- The row is one of the first `n`. -/
  lt : i.val < n.val
  /-- It holds `sock`. -/
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock)
  /-- Its send queue is not empty. -/
  nonempty : sock.tx.len ≠ 0#usize

/-- What a wake at `w` short of `U64.MAX` with every non-empty send queue
deferred says of `s`: `w` is `U64.MAX - 1`, a deferral is set, and some row's
send queue is not empty. -/
structure WakeDeferred (s : Udp X M P R AD) (n : Usize) (w : U64) : Prop where
  /-- The wake is at `U64.MAX - 1`. -/
  at_deferral : w.val = U64.max - 1
  /-- A deferral is set. -/
  deferred : s.deferred_at ≠ core.num.U64.MAX
  /-- Some row's send queue is not empty. -/
  busy : ∃ i sock, BusyRow mem s.rows n i sock

/-- What `Layer.wake` gives from `s`, standing for the run `q` with `n` rows:
the call returns `w`; `w` is `U64.MAX` exactly when no send is queued; and
`WakeDeferred` when every non-empty send queue is deferred and `w` is short
of `U64.MAX`. -/
structure WakeOut (s : Udp X M P R AD) (q : Udp.Host.Run) (n : Usize) (w : U64) : Prop where
  /-- The call. -/
  call : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok w
  /-- `U64.MAX` exactly when no send is queued. -/
  idle : q.sending = [] ↔ w = core.num.U64.MAX
  /-- With every non-empty send queue deferred, short of `U64.MAX`: `WakeDeferred`. -/
  deferred : (∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      sock.tx.len = 0#usize ∨ (s.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true)) →
    w ≠ core.num.U64.MAX → WakeDeferred mem s n w

/-- `Layer.wake` always returns in any `Sim` state, returns `U64.MAX` iff no
sends are queued (`q.sending = []`), and returns `U64.MAX - 1` when all
non-empty send queues are deferred. -/
theorem wake_sim
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) :
    ∃ w : U64, WakeOut mem s q n w := by
  have hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows i; exact ⟨o, hrowAt.row⟩
  have hnil_of_all0 : (∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      sock.tx.len = 0#usize) → q.sending = [] := by
    intro hall0
    obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
    have hflat : (List.range n.val).flatMap g = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro j hj
      rw [List.mem_range] at hj
      have hjb : j < 2 ^ UScalarTy.Usize.numBits := by have := n.hBounds; scalar_tac
      let ji : Usize := UScalar.ofNatCore j hjb
      have hjv : ji.val = j := UScalar.ofNatCore_val_eq hjb
      obtain ⟨o, ho⟩ := hrow ji
      rcases o with _ | sock
      · have := (hgn ji (by omega) ho).1; rwa [hjv] at this
      · have htx0 := hall0 ji sock (by omega) ho
        obtain ⟨es, met, pay, htq⟩ := (hg ji sock (by omega) ho).tx
        have hv := htq.view
        have hfa := htq.sends
        have hes0 : es = [] := List.eq_nil_of_length_eq_zero (by have := hv.len; rw [htx0] at this; simpa using this.symm)
        subst hes0
        rw [List.forall₂_nil_left_iff] at hfa
        rwa [hjv] at hfa
    rw [hflat] at hperm
    exact List.perm_nil.1 hperm.symm
  have hall0_of_nil : q.sending = [] → ∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      sock.tx.len = 0#usize := by
    intro hnil i sock hi hsock
    obtain ⟨g, hg, _, hperm⟩ := hs.rows
    obtain ⟨es0, met, pay, htq⟩ := (hg i sock hi hsock).tx
    have hv := htq.view
    have hge : g i.val = [] := by
      have hfl : (List.range n.val).flatMap g = [] := by rw [hnil] at hperm; exact List.Perm.eq_nil hperm
      exact List.flatMap_eq_nil_iff.mp hfl i.val (List.mem_range.mpr hi)
    have hes_nil : es0 = [] := by
      cases es0 with
      | nil => rfl
      | cons _ _ => have hfa := htq.sends; rw [hge] at hfa; cases hfa
    exact UScalar.eq_of_val_eq (by rw [hv.len, hes_nil]; rfl)
  by_cases hdef : s.deferred_at = core.num.U64.MAX
  · set a0 : Usize := if s.turn < n then s.turn else 0#usize with ha0
    obtain ⟨r, hr, hm⟩ := next_sender_loop_spec (X := X) mem s.rows n a0.val
      hrow n.val a0 0#usize (by simp) (by simp) (fun h => by
        simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
        rw [Nat.mod_eq_of_lt]
        rw [ha0]; split
        · scalar_tac
        · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
    have hns : Udp.next_sender mem s = ok r := by
      unfold Udp.next_sender
      simp only [hs.count, bind_ok]
      rw [show (if s.turn < n then ok s.turn else ok 0#usize : Result Usize) = ok a0 by
        rw [ha0]; split <;> rfl, bind_ok, hr]
    cases r with
    | none =>
      have hall0 : ∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
          sock.tx.len = 0#usize := by
        intro i sock hi hsi
        obtain ⟨k, hk, hkv⟩ := reach a0.val n.val i.val hi
        exact hm k (by simp) hk i hkv.symm sock hsi
      refine ⟨core.num.U64.MAX,
        { call := (by
            unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
            simp [hdef, hns]),
          idle := ⟨fun _ => rfl, fun _ => hnil_of_all0 hall0⟩,
          deferred := fun _ hne => absurd rfl hne }⟩
    | some at' =>
      obtain ⟨hatn, sock, hsock, hne⟩ := hm
      refine ⟨0#u64,
        { call := (by
            unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
            simp [hdef, hns]),
          idle := ⟨fun hnil => absurd (hall0_of_nil hnil at' sock hatn hsock) hne,
            fun h0 => absurd h0 (by decide)⟩,
          deferred := fun hall _ => by
            rcases hall at' sock hatn hsock with h0 | ⟨hdne, -⟩
            · exact absurd h0 hne
            · exact absurd hdef hdne }⟩
  · obtain ⟨w, hwd'⟩ := wake_deferred_loop_spec (X := X) mem
      s.rows n hrow n.val 0#usize false (by simp) (by simp)
    have hw := hwd'.loop
    have h1 := hwd'.idle
    have h2 := hwd'.idle_of
    have h3 := hwd'.deferred
    have hwd : Udp.wake_deferred mem s = ok w := by
      unfold Udp.wake_deferred; simp [hs.count, hw]
    refine ⟨w,
      { call := (by
          unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
          simp [hdef, hwd]),
        idle := ⟨fun hnil => h2 (fun i sock _ hi hsi => hall0_of_nil hnil i sock hi hsi) rfl,
          fun hwm => hnil_of_all0 (fun i sock hi hsi => (h1 hwm).2 i sock (by simp) hi hsi)⟩,
        deferred := fun hall hne => ?_ }⟩
    have hwval : w.val = U64.max - 1 :=
      h3 (fun i sock _ hi hsi => (hall i sock hi hsi).imp id And.right) hne
    have hex : ∃ i sock, BusyRow mem s.rows n i sock := by
      by_contra hno
      exact hne (h2 (fun i sock _ hi hsi => by
        by_contra hne0
        exact hno ⟨i, sock, { lt := hi, row := hsi, nonempty := hne0 }⟩) rfl)
    exact { at_deferral := hwval, deferred := hdef, busy := hex }

end UdpLayerSim
