import TcpLayerOutputLemmas

/-! # The segment a path retry plans

After a smaller path MTU, `Conn::plan_path_retry` (`output.rs`) sends again
the next portion of an outstanding packet larger than Eff.snd.MSS.
`plan_path_retry_within`: the segment it plans starts at or past SND.UNA,
ends at or below the flight's retry end, and carries at most Eff.snd.MSS
octets. With the retry end at or below SND.MAX, it lies within text sent
before. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerPathRetry

open TcpLayerArrive (ok_inj bind_ok_inv add_ok min64_val)
open TcpLayerAcceptable (sat_val)
open TcpLayerSegmentOut (max64_val data_mss_le)

section within
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem first_hole_loop_within (fuel : Nat) (rows : Slice assemble.Run) (len : Usize)
    (frm mx cur : U64) (i : Usize) (hs he : U64)
    (hfuel : len.val - i.val ≤ fuel) (hfc : frm.val ≤ cur.val)
    (h : assemble.first_hole_loop rows len mx cur i = ok (hs, he)) (hlt : hs.val < he.val) :
    frm.val ≤ hs.val ∧ he.val ≤ mx.val := by
  induction fuel generalizing cur i with
  | zero =>
    unfold assemble.first_hole_loop at h
    have hge : ¬ (i < len) := by
      intro hlt
      have : i.val < len.val := hlt
      omega
    simp only [hge, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨hfc, Nat.le_refl _⟩
  | succ fuel ih =>
    unfold assemble.first_hole_loop at h
    split at h
    · rename_i hlt'
      have hltv : i.val < len.val := hlt'
      obtain ⟨run, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
        have hi1v : i1.val = i.val + 1 := add_ok i 1#usize i1 hi1
        exact ih cur i1 (by omega) hfc h
      · rename_i hgt
        have hgtv : cur.val < run.end.val := by
          have : ¬ (run.end.val ≤ cur.val) := hgt
          omega
        split at h
        · obtain ⟨m, hm, h⟩ := bind_ok_inv h
          have hmv := min64_val _ _ _ hm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          exact ⟨hfc, by omega⟩
        · rename_i hsc
          have hscv : run.start.val ≤ cur.val := by
            have : ¬ (cur.val < run.start.val) := hsc
            omega
          split at h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
            exact absurd hlt (Nat.lt_irrefl _)
          · obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
            have hi1v : i1.val = i.val + 1 := add_ok i 1#usize i1 hi1
            exact ih run.end i1 (by omega) (by omega) h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨hfc, Nat.le_refl _⟩

/-- A hole `Runs::first_hole` answers from `from` up to `max` lies between
them. -/
theorem first_hole_within (r : assemble.Runs E) (frm mx hs he : U64)
    (h : assemble.Runs.first_hole eR eM r frm mx = ok (hs, he)) (hlt : hs.val < he.val) :
    frm.val ≤ hs.val ∧ he.val ≤ mx.val := by
  unfold assemble.Runs.first_hole at h
  obtain ⟨s, -, h⟩ := bind_ok_inv h
  unfold assemble.first_hole at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact absurd hlt (Nat.lt_irrefl _)
  · exact first_hole_loop_within r.len.val s r.len frm mx frm 0#usize hs he (by simp)
      (Nat.le_refl _) h hlt

private theorem oversized_loop_within (fuel : Nat) (f : flight.Flight E) (una mss cursor : U64)
    (offset : Usize) (run : assemble.Run)
    (hfuel : f.len.val - offset.val ≤ fuel) (hcu : una.val ≤ cursor.val)
    (h : flight.Flight.oversized_loop eR eM f una mss cursor offset = ok (some run)) :
    una.val ≤ run.start.val ∧ cursor.val < run.end.val ∧ run.end.val ≤ f.retry_end.val := by
  induction fuel generalizing offset with
  | zero =>
    unfold flight.Flight.oversized_loop at h
    have hge : ¬ (offset < f.len) := by
      intro hlt
      have : offset.val < f.len.val := hlt
      omega
    simp only [hge, ↓reduceIte] at h
    cases ok_inj h
  | succ fuel ih =>
    unfold flight.Flight.oversized_loop at h
    split at h
    · rename_i hlt
      have hltv : offset.val < f.len.val := hlt
      obtain ⟨group, -, h⟩ := bind_ok_inv h
      obtain ⟨packet, -, h⟩ := bind_ok_inv h
      obtain ⟨en, hen, h⟩ := bind_ok_inv h
      have henv := min64_val _ _ _ hen
      obtain ⟨st, hst, h⟩ := bind_ok_inv h
      have hstv := max64_val _ _ _ hst
      split at h
      · cases ok_inj h
      · rename_i hgt
        have hgtv : cursor.val < en.val := by
          have : ¬ (en.val ≤ cursor.val) := hgt
          omega
        obtain ⟨d, -, h⟩ := bind_ok_inv h
        have next : ∀ (offset1 : Usize), offset + 1#usize = ok offset1 →
            flight.Flight.oversized_loop eR eM f una mss cursor offset1 = ok (some run) →
            una.val ≤ run.start.val ∧ cursor.val < run.end.val ∧ run.end.val ≤ f.retry_end.val := by
          intro offset1 ho h
          have hov : offset1.val = offset.val + 1 := add_ok offset 1#usize offset1 ho
          exact ih offset1 (by omega) h
        have here : ∀ (i1 : U64), seq.max64 st cursor = ok i1 →
            ok (some ({ start := i1, «end» := en } : assemble.Run)) = ok (some run) →
            una.val ≤ run.start.val ∧ cursor.val < run.end.val ∧ run.end.val ≤ f.retry_end.val := by
          intro i1 hi1 h
          have hi1v := max64_val _ _ _ hi1
          obtain rfl := Option.some.inj (ok_inj h)
          exact ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
        split at h
        · obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
          exact here i1 hi1 h
        · split at h
          · obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
            exact here i1 hi1 h
          · split at h
            · obtain ⟨i1, -, h⟩ := bind_ok_inv h
              obtain ⟨ne, hne, h⟩ := bind_ok_inv h
              have hnev := min64_val _ _ _ hne
              obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
              have hi2v : i2.val = ne.val - packet.end.val := by
                simp only [lift] at hi2
                obtain rfl := ok_inj hi2
                exact sat_val _ _
              have far : ∀ (r : assemble.Run), ne.val > packet.end.val →
                  ok (some ({ start := packet.end, «end» := ne } : assemble.Run)) = ok (some r) →
                  una.val ≤ r.start.val ∧ cursor.val < r.end.val ∧ r.end.val ≤ f.retry_end.val := by
                intro r hgt' h
                obtain rfl := Option.some.inj (ok_inj h)
                exact ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
              split at h
              · rename_i hm
                have hmv : mss.val < i2.val := hm
                exact far run (by omega) h
              · split at h
                · rename_i hgt'
                  have hgt'v : packet.end.val < ne.val := hgt'
                  split at h
                  · exact far run hgt'v h
                  · obtain ⟨offset1, ho, h⟩ := bind_ok_inv h
                    exact next offset1 ho h
                · obtain ⟨offset1, ho, h⟩ := bind_ok_inv h
                  exact next offset1 ho h
            · obtain ⟨offset1, ho, h⟩ := bind_ok_inv h
              exact next offset1 ho h
    · cases ok_inj h

/-- `Flight::oversized` answers a packet portion from SND.UNA up to the
retry end, ending past the position it was asked from. -/
theorem oversized_within (f : flight.Flight E) (frm una mss : U64) (run : assemble.Run)
    (h : flight.Flight.oversized eR eM f frm una mss = ok (some run)) :
    una.val ≤ run.start.val ∧ frm.val < run.end.val ∧ run.end.val ≤ f.retry_end.val := by
  unfold flight.Flight.oversized at h
  obtain ⟨cursor, hc, h⟩ := bind_ok_inv h
  have hcv := max64_val _ _ _ hc
  obtain ⟨offset, -, h⟩ := bind_ok_inv h
  obtain ⟨a1, a2, a3⟩ :=
    oversized_loop_within eR eM f.len.val f una mss cursor offset run (Nat.sub_le _ _) (by omega) h
  exact ⟨a1, by omega, a3⟩

theorem plan_again_fields (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok p) :
    p.seq = start ∧ p.text = text := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, -, h⟩ := bind_ok_inv h
  obtain ⟨fl, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain rfl := ok_inj h
    exact ⟨rfl, rfl⟩
  · obtain rfl := ok_inj h
    exact ⟨rfl, rfl⟩

/-- RFC 9293 section 3.8.1 (retransmission), RFC 8201/RFC 1191 (a smaller
path MTU): the segment `Conn::plan_path_retry` plans starts at or past
SND.UNA, ends at or below the flight's retry end, and carries at most
Eff.snd.MSS octets. -/
theorem plan_path_retry_within (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_path_retry iR iM eR eM c = ok (some p)) :
    c.incarnation.send.una.val ≤ p.seq.val ∧ p.seq.val + p.text.val ≤ c.flight.retry_end.val ∧
      p.text.val ≤ c.incarnation.agreed.send_mss.val := by
  unfold output.Conn.plan_path_retry at h
  split at h
  · cases ok_inj h
  · split at h
    · cases ok_inj h
    · obtain ⟨edge, -, h⟩ := bind_ok_inv h
      obtain ⟨cursor, -, h⟩ := bind_ok_inv h
      have inv0 : ∀ q, (none : Option output.Plan) = some q →
          c.incarnation.send.una.val ≤ q.seq.val ∧ q.seq.val + q.text.val ≤ c.flight.retry_end.val ∧
            q.text.val ≤ c.incarnation.agreed.send_mss.val := by
        intro q hq; cases hq
      generalize (none : Option output.Plan) = plan at h inv0
      generalize hsc : true = scanning at h
      obtain ⟨fuel, hfuel⟩ : ∃ fuel, (scanning = true → edge.val - cursor.val < fuel) :=
        ⟨edge.val - cursor.val + 1, fun _ => by omega⟩
      clear hsc
      induction fuel generalizing cursor scanning plan with
      | zero =>
        unfold output.Conn.plan_path_retry_loop at h
        cases scanning with
        | true => exact absurd (hfuel rfl) (Nat.not_lt_zero _)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact inv0 p (ok_inj h)
      | succ n ih =>
        unfold output.Conn.plan_path_retry_loop at h
        cases scanning with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact inv0 p (ok_inj h)
        | true =>
          simp only [↓reduceIte] at h
          have hlt := hfuel rfl
          obtain ⟨o4, ho4, h⟩ := bind_ok_inv h
          cases o4 with
          | none => exact ih _ _ inv0 _ h (fun hf => by cases hf)
          | some packet =>
            obtain ⟨pa1, pa2, pa3⟩ := oversized_within eR eM _ _ _ _ _ ho4
            obtain ⟨i34, hi34, h⟩ := bind_ok_inv h
            have hi34v := min64_val _ _ _ hi34
            obtain ⟨⟨start, en⟩, hse, h⟩ := bind_ok_inv h
            obtain ⟨plan1, hplan1, h⟩ := bind_ok_inv h
            have inv1 : ∀ q, plan1 = some q →
                c.incarnation.send.una.val ≤ q.seq.val ∧ q.seq.val + q.text.val ≤ c.flight.retry_end.val ∧
                  q.text.val ≤ c.incarnation.agreed.send_mss.val := by
              intro q hq
              split at hplan1
              · rename_i hse_lt
                have hselt : start.val < en.val := hse_lt
                obtain ⟨fs1, fs2⟩ := first_hole_within eR eM _ _ _ _ _ hse hselt
                obtain ⟨i35, hi35, hplan1⟩ := bind_ok_inv hplan1
                have hi35v : i35.val = en.val - start.val := by
                  have := TcpLayerArrive.sub_ok _ _ _ hi35
                  exact this.2
                obtain ⟨i36, hi36, hplan1⟩ := bind_ok_inv hplan1
                have hi36v := data_mss_le iR iM eR eM _ _ hi36
                obtain ⟨text, htext, hplan1⟩ := bind_ok_inv hplan1
                have htextv := min64_val _ _ _ htext
                split at hplan1
                · obtain ⟨pp, hpp, hplan1⟩ := bind_ok_inv hplan1
                  obtain ⟨hs1, hs2⟩ := plan_again_fields iR iM eR eM _ _ _ _ hpp
                  obtain rfl := ok_inj hplan1
                  obtain rfl := Option.some.inj hq
                  rw [hs1, hs2]
                  simp only at hi36v
                  refine ⟨by omega, by omega, by omega⟩
                · obtain rfl := ok_inj hplan1
                  exact inv0 q hq
              · obtain rfl := ok_inj hplan1
                exact inv0 q hq
            split at h
            · exact ih _ _ inv1 _ h (fun hs => by
                have : packet.end.val < edge.val := by simpa using hs
                omega)
            · exact ih _ _ inv1 _ h (fun hf => by cases hf)

end within

end TcpLayerPathRetry
