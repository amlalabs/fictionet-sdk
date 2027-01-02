import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import LayerRfc
import Pool
import TcpLayer.Effect.Arrive.SegOf
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Top.CallForm.ReportClosed
import TcpLayer.Effect.Tcp.OweWithTs
import LayerDeferred
import TcpLayer.Effect.Conn.ResetTos

/-! # Queueing an owed reset

`owe_push_spec`: `Tcp.owe_with_ts` with room in the owed-reset ring appends the reply to
the queue `QueueMatch` reads and leaves the rows, the report flag, what was put off and
the clock as they were. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTop

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

theorem owe_push_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    {cap : Nat} {s : Tcp M Bf Rn Rw Ow} {q : List TcpProtoSpec.HostCalls.QueuedReply}
    (hq : QueueMatch lw cap s q) (hlt : s.owed_len.val < cap) (ends : conn.Ends)
    (rep : arrive.Reply) (hne : rep ≠ .None)
    (ts_present : Bool) (ts_val ts_ecr : U32)
    (arr : TcpProtoSpec.HostForm.Arriving)
    (hdest : arr.destination = localAddrOf ends.network)
    (hsrc : arr.source = remoteAddrOf ends.network)
    {traffic : U8} (service : arr.s.ip.diffserv = traffic.val / 4)
    (quiet : rep ≠ .Advise := by nofun) :
    ∃ (s' : Tcp M Bf Rn Rw Ow) (o : Owed),
      Tcp.owe_with_ts mem s ends rep (traffic &&& 252#u8) none ts_present ts_val ts_ecr = ok s' ∧
      o.ends = ends ∧
      (match rep with
        | .None => False
        | .Advise => False
        | .Reset sq => o.seq = sq ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
        | .ResetAck ak => o.seq = 0#u32 ∧ o.ack = ak ∧ o.flags = (arrive.RST ||| arrive.ACK)) ∧
      QueueMatch lw cap s' (q ++ [.reply arr arr.s.ip.diffserv (owedSentSeg o) (owedBytes o)]) ∧
      s'.rows = s.rows ∧ s'.reports_owed = s.reports_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧ s'.clock = s.clock := by
  obtain ⟨back, hmut, hback⟩ := lw.as_mut s.owed
  have hnot : ¬ (s.owed_len >= Slice.len (lw.view s.owed)) := by
    intro hge; have : (Slice.len (lw.view s.owed)).val ≤ s.owed_len.val := hge
    rw [Slice.len_val, hq.cap_eq] at this; omega
  have hroom : s.owed_len < Slice.len (lw.view s.owed) := by
    have := hnot; simp only [ge_iff_le, not_le] at this; exact this
  have hsum_le : s.owed_start.val + s.owed_len.val ≤ UScalar.max .Usize := by
    rw [usize_max_eq]; have := hq.start_lt; have := hq.cap_add; omega
  obtain ⟨at0, hat0, hat0v⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := s.owed_len) hsum_le)
  have hmod : ∃ at1, (if at0 >= Slice.len (lw.view s.owed) then at0 - Slice.len (lw.view s.owed) else ok at0) = ok at1 ∧
      at1.val = (s.owed_start.val + s.owed_len.val) % cap ∧ at1.val < (lw.view s.owed).length := by
    by_cases hge : at0 >= Slice.len (lw.view s.owed)
    · simp only [hge, ↓reduceIte]
      have hge' : cap ≤ at0.val := by
        have : (Slice.len (lw.view s.owed)).val ≤ at0.val := hge
        rwa [Slice.len_val, hq.cap_eq] at this
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.sub_spec (x := at0)
        (y := Slice.len (lw.view s.owed)) (by rw [Slice.len_val, hq.cap_eq]; exact hge'))
      refine ⟨at1, hat1, ?_, ?_⟩
      · rw [hat1v.1, Slice.len_val, hq.cap_eq, hat0v]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := hq.start_lt; omega)]
      · rw [hat1v.1, Slice.len_val, hq.cap_eq]; have := hq.start_lt; omega
    · simp only [hge, ↓reduceIte]
      have hlt' : at0.val < cap := by
        have : ¬ (Slice.len (lw.view s.owed)).val ≤ at0.val := hge
        rw [Slice.len_val, hq.cap_eq] at this; omega
      refine ⟨at0, rfl, ?_, by rw [hq.cap_eq]; exact hlt'⟩
      rw [hat0v, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨at1, hat1, hat1m, hat1_lt⟩ := hmod
  obtain ⟨len1, hlen1, hlen1v⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_len) (y := 1#usize)
    (by rw [usize_max_eq]; have := hq.cap_add; simp; omega))
  have finish_push : ∀ (o : Owed),
      o.ends = ends →
      (match rep with
        | .None => False
        | .Advise => False
        | .Reset sq => o.seq = sq ∧ o.ack = 0#u32 ∧ o.flags = arrive.RST
        | .ResetAck ak => o.seq = 0#u32 ∧ o.ack = ak ∧ o.flags = (arrive.RST ||| arrive.ACK)) →
      o.syn_mss = 0#u16 → o.tos = traffic &&& 252#u8 →
      ∀ (places1 : Slice Owed), Slice.update (lw.view s.owed) at1 o = ok places1 →
      QueueMatch lw cap { s with owed := back places1, owed_len := len1 }
        (q ++ [.reply arr arr.s.ip.diffserv (owedSentSeg o) (owedBytes o)]) := by
    intro o ho_ends _ ho_mss ho_tos places1 hupd
    obtain ⟨p1', hp1', hp1'v⟩ := ok_of_spec (Slice.update_spec (lw.view s.owed) at1 o hat1_lt)
    rw [hupd] at hp1'; obtain rfl := ok_inj hp1'
    have hlen_p1 : places1.length = (lw.view s.owed).length := by
      simp [Slice.length, hp1'v]
    have hv : lw.view (back places1) = places1 := hback places1 hlen_p1
    have hvp : (lw.view (back places1)).val = (lw.view s.owed).val.set at1.val o := by
      rw [hv, hp1'v]; simp [Slice.set, Slice.setAtNat]
    refine
      { cap_eq := by rw [hv, hlen_p1, hq.cap_eq]
        cap_pos := hq.cap_pos
        cap_add := hq.cap_add
        start_lt := hq.start_lt
        len_le := by dsimp only; simp at hlen1v; omega
        q_len := by dsimp only; simp [hq.q_len, hlen1v]
        entry := fun k hk => ?_
        syn_mss := fun k hk o' got => ?_ }
    have hk_le : k ≤ q.length := by simp at hk; omega
    by_cases hkq : k < q.length
    · have hne_idx : (s.owed_start.val + k) % cap ≠ at1.val := by
        rw [hat1m]
        exact mod_add_ne hq.start_lt (by rw [← hq.q_len]; exact hkq) hlt
      have hget_q : (q ++ [.reply arr arr.s.ip.diffserv (owedSentSeg o) (owedBytes o)])[k] = q[k] :=
        List.getElem_append_left hkq
      have hget_v : (lw.view (back places1)).val[(s.owed_start.val + k) % cap]'(by show _ < (lw.view (back places1)).length; rw [hv, hlen_p1, hq.cap_eq]; exact Nat.mod_lt _ hq.cap_pos) =
          (lw.view s.owed).val[(s.owed_start.val + k) % cap]'(by show _ < (lw.view s.owed).length; rw [hq.cap_eq]; exact Nat.mod_lt _ hq.cap_pos) := by
        simp only [hvp, List.getElem_set_ne (Ne.symm hne_idx)]
      simp only [hget_q, hget_v]
      exact hq.entry k hkq
    · have hkeq : k = q.length := by omega
      subst hkeq
      have hget_q : (q ++ [.reply arr arr.s.ip.diffserv (owedSentSeg o) (owedBytes o)])[q.length] =
          .reply arr arr.s.ip.diffserv (owedSentSeg o) (owedBytes o) := by
        simp
      have hidx_eq : (s.owed_start.val + q.length) % cap = at1.val := by
        rw [hq.q_len, hat1m]
      have hget_v : (lw.view (back places1)).val[(s.owed_start.val + q.length) % cap]'(by show _ < (lw.view (back places1)).length; rw [hv, hlen_p1, hq.cap_eq]; exact Nat.mod_lt _ hq.cap_pos) = o := by
        simp only [hvp, hidx_eq, List.getElem_set_self]
      exact ⟨arr, _, owedSentSeg o, owedBytes o, hget_q, by simp [hget_v], by simp [hget_v],
        by simp [hget_v, ho_ends, hdest], by simp [hget_v, ho_ends, hsrc],
        by rw [hget_v, ho_tos, service, TcpLayerTopHandshakeSynRecvArmRstItem.tos_mask]⟩
    · -- syn_mss: the old items keep theirs, the new one has none
      change (lw.view (back places1)).val[(s.owed_start.val + k) % cap]? = some o' at got
      have hk_le : k ≤ q.length := by simp at hk; omega
      by_cases hkq : k < q.length
      · have hne_idx : (s.owed_start.val + k) % cap ≠ at1.val := by
          rw [hat1m]
          exact mod_add_ne hq.start_lt (by rw [← hq.q_len]; exact hkq) hlt
        rw [hvp, List.getElem?_set_ne (Ne.symm hne_idx)] at got
        exact hq.syn_mss k hkq o' got
      · have hkeq : k = q.length := by omega
        subst hkeq
        have hidx_eq : (s.owed_start.val + q.length) % cap = at1.val := by
          rw [hq.q_len, hat1m]
        rw [hvp, hidx_eq, List.getElem?_set_self (by simpa [Slice.length] using hat1_lt)] at got
        cases got
        exact ho_mss
  cases rep with
  | None => exact absurd rfl hne
  | Advise => exact absurd rfl quiet
  | Reset sq =>
    dsimp only
    let o : Owed :=
      { ends := ends, seq := sq, ack := 0#u32, flags := arrive.RST, syn_mss := 0#u16,
        tos := traffic &&& 252#u8, hop_limit := none, ts_present := ts_present, ts_val := ts_val, ts_ecr := ts_ecr,
        goes_first := false }
    obtain ⟨places1, hupd, -⟩ := ok_of_spec (Slice.update_spec (lw.view s.owed) at1 o hat1_lt)
    refine ⟨_, o, (TcpEffect.owe_with_ts_effect mem s ends _ (traffic &&& 252#u8) none ts_present ts_val ts_ecr _).mpr
      (.reset (r := (true, { s with owed := back places1, owed_len := len1 })) rfl
        (.queued hmut hroom hat0 (by unfold TcpEffect.wrapAt; exact hat1) hupd hlen1)),
      rfl, ⟨rfl, rfl, rfl⟩, finish_push o rfl ⟨rfl, rfl, rfl⟩ rfl rfl places1 hupd, rfl, rfl, rfl, rfl, rfl⟩
  | ResetAck ak =>
    dsimp only
    let o : Owed :=
      { ends := ends, seq := 0#u32, ack := ak, flags := arrive.RST ||| arrive.ACK, syn_mss := 0#u16,
        tos := traffic &&& 252#u8, hop_limit := none, ts_present := ts_present, ts_val := ts_val, ts_ecr := ts_ecr,
        goes_first := false }
    obtain ⟨places1, hupd, -⟩ := ok_of_spec (Slice.update_spec (lw.view s.owed) at1 o hat1_lt)
    refine ⟨_, o, (TcpEffect.owe_with_ts_effect mem s ends _ (traffic &&& 252#u8) none ts_present ts_val ts_ecr _).mpr
      (.resetAck (r := (true, { s with owed := back places1, owed_len := len1 })) rfl
        (.queued hmut hroom hat0 (by unfold TcpEffect.wrapAt; exact hat1) hupd hlen1)),
      rfl, ⟨rfl, rfl, rfl⟩, finish_push o rfl ⟨rfl, rfl, rfl⟩ rfl rfl places1 hupd, rfl, rfl, rfl, rfl, rfl⟩

end TcpLayerTop
