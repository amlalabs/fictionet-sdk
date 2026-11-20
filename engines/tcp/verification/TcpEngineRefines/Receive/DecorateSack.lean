import TcpEngineRefines.Receive.ReportBlocks
import TcpEngineRefines.DecorateFlags

/-! # `decorate`'s SACK step

RFC 2018 sections 2 to 4 (`TcpSpec.decorateSack`), both sides: a SYN of a
connection with SACK enabled carries SACK-permitted; an ACK that is not a
reset carries the blocks `report_blocks` lists, written into the option's
array through `wire`, when there are any. `report_blocks_spec` gives the
blocks; this file proves the write loop (`decorate_sack_loop_spec`) and the
whole step (`decorate_sack_spec`).

`decorateSack_wire`: `finishEffects` decorates from its `wireState`, which
differs from the TCB only in the timestamp state of a reset outside the
synchronized states; the SACK step reads neither on such a segment.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- A bind of a step known to return `a`. -/
theorem bind_eq_of {α β : Type} {m : Result α} {a : α} (h : m = ok a) (f : α → Result β) :
    (m >>= f) = f a := by
  rw [h, bind_tc_ok]

/-- A block in the spec's positions, on the wire. -/
def wireBlock (x : U64 × U64) : TcpSpec.SackBlock :=
  ⟨TcpSpec.wireSeq (unpos x).1, TcpSpec.wireSeq (unpos x).2⟩

/-- The write loop from place `i`: places `i` to `len` of the option's
array take the wire form of the blocks; every other field and place stays. -/
theorem decorate_sack_loop_spec (blocks : Array (U64 × U64) 4#usize) (len : Usize)
    (hl : len.val ≤ 4) :
    ∀ (d : Nat) (o : types.Options) (i : Usize), len.val - i.val = d → i.val ≤ len.val →
      ∃ a, rules.TcpConnection.decorate_sack_loop o blocks len i = ok { o with sack := a } ∧
        (∀ k, k < i.val → a.val[k]? = o.sack.val[k]?) ∧
        ∀ k, i.val ≤ k → k < len.val → (a.val[k]?).map sackBlock = (blocks.val[k]?).map wireBlock := by
  intro d
  induction d with
  | zero =>
    intro o i hd hi
    refine ⟨o.sack, ?_, fun _ _ => rfl, fun k h1 h2 => by omega⟩
    unfold rules.TcpConnection.decorate_sack_loop
    have hn : ¬ i < len := by
      intro c
      have : i.val < len.val := c
      omega
    simp only [hn, ↓reduceIte]
  | succ d ih =>
    intro o i hd hi
    have hlt : i.val < len.val := by omega
    have hc : i < len := hlt
    have hb : i.val < blocks.val.length := by simp; omega
    have ho : i.val < o.sack.val.length := by simp; omega
    unfold rules.TcpConnection.decorate_sack_loop
    simp only [hc, ↓reduceIte]
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec blocks i hb)
    simp only [hx, bind_ok]
    obtain ⟨x1, x2⟩ := x
    obtain ⟨l, hl', hlv⟩ := wire_rpos x1 ((x1.val : Int) - 2 ^ 32) (by unfold rpos; omega)
    obtain ⟨r, hr', hrv⟩ := wire_rpos x2 ((x2.val : Int) - 2 ^ 32) (by unfold rpos; omega)
    obtain ⟨a1, ha1, ha1v⟩ := TableProofs.ok_of_spec
      (Array.update_spec o.sack i ({ left := l, right := r } : types.SackBlock) ho)
    obtain ⟨i1, h1, h1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have l1 : i1.val = i.val + 1 := by rw [h1v]; rfl
    obtain ⟨a, ha, hkeep, hset⟩ := ih { o with sack := a1 } i1 (by omega) (by omega)
    refine ⟨a, ?_, ?_, ?_⟩
    · refine (bind_eq_of hl' _).trans ?_
      refine (bind_eq_of hr' _).trans ?_
      refine (bind_eq_of ha1 _).trans ?_
      refine (bind_eq_of h1 _).trans ?_
      exact ha
    · intro k hk
      rw [hkeep k (by omega), ha1v]
      have : i.val ≠ k := by omega
      simp [this]
    · intro k h1' h2'
      by_cases e : k = i.val
      · subst e
        rw [hkeep _ (by omega)]
        dsimp only
        have e1 : a1.val[i.val]? = some ⟨l, r⟩ := by rw [ha1v, Array.set_val_eq]; exact List.getElem?_set_self ho
        rw [e1, List.getElem?_eq_getElem hb, ← hxv]
        simp only [Option.map_some]
        congr 1
        show (⟨seq l, seq r⟩ : TcpSpec.SackBlock) = ⟨_, _⟩
        rw [hlv, hrv]
        rfl
      · exact hset k (by omega) h2'

/-- The view of a raw segment's options with SACK-permitted set. -/
theorem options_permit (o : types.Options) (raw : o.sack_permitted = false ∧ o.sack_len.val = 0) :
    options { o with sack_permitted := true } = options o ++ [.sackPermitted] := by
  rcases o with ⟨mss, ws, ts, sp, sack, len⟩
  simp only at raw
  obtain ⟨rfl, hl⟩ := raw
  unfold options
  simp [hl]

/-- The view of a raw segment's options with `n` SACK blocks written. -/
theorem options_blocks (o : types.Options) (raw : o.sack_permitted = false ∧ o.sack_len.val = 0)
    (a : Array types.SackBlock 4#usize) (n : U8) (hn : n.val ≠ 0) :
    options { o with sack := a, sack_len := n } =
      options o ++ [.sack ((a.val.take n.val).map sackBlock)] := by
  rcases o with ⟨mss, ws, ts, sp, sack, len⟩
  simp only at raw
  obtain ⟨rfl, hl⟩ := raw
  unfold options
  simp [hl, hn]

/-- `finishEffects`'s `wireState` changes only the timestamp state, and only
on a reset outside the synchronized states; the SACK step reads neither on
a reset, and `reportBlocks` never reads `tsRecent`. -/
theorem decorateSack_wire (t : TcpSpec.Tcb) (st : Bool) (rc : Option (U32 × U64))
    (q : TcpSpec.Segment) (h : q.rst = true ∨ st = t.timestampsActive) :
    TcpSpec.decorateSack (wireTcb t st rc) q = TcpSpec.decorateSack t q := by
  rcases h with h | h
  · unfold TcpSpec.decorateSack
    simp only [h, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  · subst h
    rfl

/-- RFC 2018 sections 2 to 4 (`TcpSpec.decorateSack`), both sides: on a raw
segment, `decorate_sack` changes only the options, and the segment's view
is the spec's: SACK-permitted on a SYN with SACK enabled, else the blocks
`reportBlocks` lists on an ACK that is not a reset. -/
theorem decorate_sack_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (body : Body W s t) (serves : W.Serves s.services) (above : ∀ e ∈ t.held, t.rcvNext < e.1)
    (hist : ∀ h ∈ t.sackHistory, h.1 < h.2) (p : types.Segment B) (raw : Raw p)
    (exact : PayloadExact W.view p.payload) :
    ∃ o, rules.TcpConnection.decorate_sack W.asRef W.asMut W.clone W.services s p =
        ok { p with options := o } ∧
      segment W.view { p with options := o } = TcpSpec.decorateSack t (segment W.view p) := by
  have r := body.tcb
  unfold rules.TcpConnection.decorate_sack
  simp only [has_syn, has_rst, has_ack, bind_ok]
  rw [r.sackEnabled]
  unfold TcpSpec.decorateSack
  rw [segment_syn, segment_rst, segment_ack]
  by_cases hs : (p.flags.val.testBit 1 && t.sackEnabled) = true
  · simp only [hs, ↓reduceIte]
    refine ⟨{ p.options with sack_permitted := true }, rfl, ?_⟩
    show TcpSpec.Segment.mk _ _ _ = _
    rw [options_permit p.options raw]
    rfl
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    by_cases ha : p.flags.val.testBit 2 = false ∧ p.flags.val.testBit 4 = true
    · obtain ⟨hr, hk⟩ := ha
      simp only [hr, hk, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_self,
        ↓reduceIte, Bool.not_false, Bool.true_and, Bool.and_true]
      set wd := !(segment W.view p).data.isEmpty with hwd
      obtain ⟨out, len, hrb, hl4, hv⟩ := report_blocks_spec W body serves above hist wd
      have hlen : len.val = (TcpSpec.reportBlocks t wd).length := by
        rw [← hv, List.length_map]
        have := out.property
        simp [listed, this, hl4]
      have hb : types.Payload.is_empty W.asRef p.payload = ok (segment W.view p).data.isEmpty :=
        payload_empty_spec W p.payload exact
      have hrb' : rules.TcpConnection.report_blocks W.asRef W.asMut W.clone W.services s
          (decide ¬((segment W.view p).data.isEmpty = true)) = ok (out, len) := by
        rw [← hrb, hwd]
        congr 1
      have wire_eq : (TcpSpec.reportBlocks t wd).map
          (fun b => (⟨TcpSpec.wireSeq b.1, TcpSpec.wireSeq b.2⟩ : TcpSpec.SackBlock)) =
          (listed out len).map wireBlock := by
        rw [← hv, List.map_map]
        rfl
      by_cases hpos : 0 < len.val
      · obtain ⟨a, hloop, -, hset⟩ :=
          decorate_sack_loop_spec out len hl4 len.val p.options 0#usize (by simp) (by simp)
        refine ⟨{ p.options with sack := a, sack_len := UScalar.cast .U8 len }, ?_, ?_⟩
        · refine (bind_eq_of hb _).trans ?_
          refine (bind_eq_of hrb' _).trans ?_
          have hgt : len > 0#usize := hpos
          show (if len > 0#usize then _ else ok p) = _
          simp only [hgt, ↓reduceIte]
          refine (bind_eq_of hloop _).trans ?_
          exact bind_eq_of rfl _
        · have h8 : (UScalar.cast .U8 len).val = len.val := by
            rw [UScalar.cast_val_eq]
            simp only [UScalarTy.numBits]
            omega
          have ne : ¬ (TcpSpec.reportBlocks t wd).isEmpty = true := by
            rw [List.isEmpty_iff, ← List.length_eq_zero_iff]
            omega
          simp only [ne, Bool.not_false, ↓reduceIte]
          show TcpSpec.Segment.mk _ _ _ = _
          rw [options_blocks p.options raw a _ (by omega), h8, wire_eq]
          congr 3
          congr 1
          apply List.ext_getElem?
          intro k
          simp only [List.getElem?_map, List.getElem?_take, listed]
          by_cases hk : k < len.val
          · simp only [hk, ↓reduceIte]
            exact hset k (by simp) hk
          · simp only [hk, ↓reduceIte, Option.map_none]
      · have h0 : len.val = 0 := by omega
        refine ⟨p.options, ?_, ?_⟩
        · refine (bind_eq_of hb _).trans ?_
          refine (bind_eq_of hrb' _).trans ?_
          have hgt : ¬ len > 0#usize := hpos
          show (if len > 0#usize then _ else ok p) = _
          simp only [hgt, ↓reduceIte]
        · have e : (TcpSpec.reportBlocks t wd).isEmpty = true := by
            rw [List.isEmpty_iff, ← List.length_eq_zero_iff]
            omega
          simp only [e, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
    · refine ⟨p.options, ?_, ?_⟩
      · have hc : (decide ¬(p.flags.val.testBit 2 = true) && p.flags.val.testBit 4) = false := by
          cases h2 : p.flags.val.testBit 2 <;> cases h4 : p.flags.val.testBit 4 <;> simp_all
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
      · have hc : (!p.flags.val.testBit 2 && !(TcpSpec.reportBlocks t
            !(segment W.view p).data.isEmpty).isEmpty && p.flags.val.testBit 4) = false := by
          cases h2 : p.flags.val.testBit 2 <;> cases h4 : p.flags.val.testBit 4 <;> simp_all
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
#print axioms decorate_sack_loop_spec
#print axioms decorateSack_wire
#print axioms decorate_sack_spec

end TcpEngineRefines
