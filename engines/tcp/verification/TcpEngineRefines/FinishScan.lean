import TcpEngineRefines.FinishPlain
import TcpEngineRefines.Batch
import TcpEngineRefines.Receive.Accept

/-! # `finalize`, stage 2: the piggyback scan

RFC 9293 section 3.10.7.4. `finishEffects` first tests whether any effect
is a segment that carries an ACK with text, SYN or FIN (`piggyback`); if
so, the bare ACKs of the batch are dropped. The Rust (`finish_effects`)
scans the staged effects with `carries_more`, starting from `releasing >
0` for the deferred segments the batch end released.

- `bare_ack_spec`: `bare_ack` is `TcpSpec.bareAck` of the segment's view.
- `carries_more_spec`: one staged effect's test is `carriesMore` of its
  view.
- `finish_effects_loop0_spec`: the scan over staged effects `i..fx_len` is
  `carriesMore` of any of them.

Each segment's payload must be exact (`PayloadExact`): `bare_ack` reads
its length.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The spec's piggyback test of one effect (`TcpSpec.finishEffects`): a
segment with an ACK, no RST, and text, SYN or FIN. -/
def carriesMore : TcpSpec.Effect → Bool
  | .segment p => p.ack.isSome && !p.rst && !TcpSpec.bareAck (.segment p)
  | _ => false

/-- `finishEffects`'s `piggyback` is `carriesMore` of any effect. -/
theorem piggyback_any (es : List TcpSpec.Effect) :
    es.any (fun
      | .segment p => p.ack.isSome && !p.rst && !TcpSpec.bareAck (.segment p)
      | _ => false) = es.any carriesMore := rfl

/-- RFC 9293 section 3.10.7.4: `bare_ack` is the spec's `bareAck` of the
segment's view (an ACK with no RST, SYN, FIN or text). -/
theorem bare_ack_spec (W : World B S) (p : types.Segment B) (exact : PayloadExact W.view p.payload) :
    rules.bare_ack W.asRef p = ok (TcpSpec.bareAck (.segment (segment W.view p))) := by
  unfold rules.bare_ack
  simp only [has_ack, has_rst, has_syn, has_fin, payload_empty_spec W p.payload exact, bind_ok]
  simp only [TcpSpec.bareAck, segment_ack, segment_rst, segment_syn, segment_fin]
  cases p.flags.val.testBit 4 <;> cases p.flags.val.testBit 2 <;>
    cases p.flags.val.testBit 1 <;> cases p.flags.val.testBit 0 <;> rfl

/-- One staged effect's piggyback test is `carriesMore` of its view. -/
theorem carries_more_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (i : Usize) (o : Option (rules.Fx B))
    (hi : s.fx.val[i.val]? = some o)
    (exact : ∀ p, o = some (.Segment p) → PayloadExact W.view p.payload) :
    rules.TcpConnection.carries_more W.asRef W.asMut W.clone W.services s i =
      ok ((o.map (fun f => carriesMore (effect W.view f))).getD false) := by
  have len : s.fx.val.length = 24 := by simp [s.fx.property]
  have lt : i.val < s.fx.val.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
    (Array.index_usize_spec s.fx i (by show i.val < s.fx.val.length; exact lt))
  have hxo : x = o := by
    rw [List.getElem?_eq_getElem lt] at hi
    rw [hxv]
    exact Option.some.inj hi
  subst hxo
  unfold rules.TcpConnection.carries_more
  simp only [hx, bind_ok]
  cases x with
  | none => rfl
  | some f =>
    cases f with
    | Segment p =>
      simp only [has_ack, has_rst, bare_ack_spec W p (exact p rfl), bind_ok]
      simp only [Option.map_some, Option.getD_some, effect, carriesMore, segment_ack, segment_rst]
      cases p.flags.val.testBit 4 <;> cases p.flags.val.testBit 2 <;>
        cases TcpSpec.bareAck (.segment (segment W.view p)) <;> rfl
    | Notice n => cases n <;> rfl
    | _ => rfl

/-- The piggyback scan over the staged effects from `i5` to `i1`: it adds
`carriesMore` of any present one. -/
theorem finish_effects_loop0_spec (W : World B S) (t : control.Tcb) (i : U64)
    (sr : send.SentRing SENT) (r : send.Ranges B SLOTS) (w : receive.Window RECV RECV_WORDS)
    (sb : send.Scoreboard SACK_WORDS) (q : queue.Queue (types.IpOutput B) IPQ)
    (q1 : queue.Queue (types.Notice B) USERQ) (a : Array (Option (rules.Fx B)) 24#usize)
    (i1 : Usize) (a1 : Array (Option (types.Segment B)) DEFER) (i2 i3 : Usize)
    (o : Option (types.Segment B)) (t1 : S) (c : control.Choice) (i4 : Usize) (b b1 : Bool)
    (le : i1.val ≤ 24)
    (exact : ∀ k p, k < i1.val → a.val[k]? = some (some (.Segment p)) →
      PayloadExact W.view p.payload) :
    ∀ (d : Nat) (pg : Bool) (i5 : Usize), i1.val - i5.val = d → i5.val ≤ i1.val →
      rules.TcpConnection.finish_effects_loop0 W.asRef W.asMut W.clone W.services t i sr r w sb q q1 a i1
          a1 i2 i3 o t1 c i4 b b1 pg i5 =
        ok (pg || (((a.val.take i1.val).drop i5.val).filterMap id).any
          (fun f => carriesMore (effect W.view f))) := by
  intro d
  induction d with
  | zero =>
    intro pg i5 hd hle
    unfold rules.TcpConnection.finish_effects_loop0
    have : ¬ i5 < i1 := by intro h; have : i5.val < i1.val := h; omega
    simp only [this, ↓reduceIte]
    have none : (a.val.take i1.val).drop i5.val = [] := by
      apply List.drop_eq_nil_of_le
      simp only [List.length_take]
      omega
    simp [none]
  | succ d ih =>
    intro pg i5 hd hle
    unfold rules.TcpConnection.finish_effects_loop0
    have hlt : i5 < i1 := by show i5.val < i1.val; omega
    have len : a.val.length = 24 := by simp [a.property]
    have lt : i5.val < a.val.length := by rw [len]; omega
    let x := a.val[i5.val]
    have hget : a.val[i5.val]? = some x := List.getElem?_eq_getElem lt
    obtain ⟨i6, hi6, hi6v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i5) (y := 1#usize)
      (by scalar_tac))
    have carry := carries_more_spec W
      { tcb := t, unsent := i, sent := sr, ranges := r, window := w, peer := sb, ip := q,
        user := q1, fx := a, fx_len := i1, deferred := a1, deferred_len := i2, releasing := i3,
        retained_syn := o, services := t1, choice := c, batch_reserve := i4, owed := b,
        spent_cached := b1 }
      i5 x hget (fun p hp => exact i5.val p (by omega) (by rw [hget, hp]))
    have h6 : i6.val = i5.val + 1 := by rw [hi6v]; simp
    simp only [hlt, ↓reduceIte, carry, bind_ok, hi6]
    rw [ih (pg || (x.map (fun f => carriesMore (effect W.view f))).getD false) i6
      (by rw [h6]; omega) (by rw [h6]; omega)]
    have split : (a.val.take i1.val).drop i5.val = x :: (a.val.take i1.val).drop i6.val := by
      have lt' : i5.val < (a.val.take i1.val).length := by simp only [List.length_take]; omega
      rw [h6, List.drop_eq_getElem_cons lt']
      simp [x]
    rw [split]
    cases x with
    | none => simp
    | some f => simp [Bool.or_assoc]

#print axioms bare_ack_spec
#print axioms carries_more_spec
#print axioms finish_effects_loop0_spec

end TcpEngineRefines
