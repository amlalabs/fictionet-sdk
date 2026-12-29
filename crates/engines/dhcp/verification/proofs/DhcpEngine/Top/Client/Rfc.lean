import DhcpEngine.Top.Client.Statement
import DhcpEngine.Top.Client.Top

/-! # Every run of the DHCP client meets the RFC spec -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

/-! ## The views are the notations -/

open DhcpClientView

namespace ClientViews

section Views

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The ghost fields as a tuple. -/
def gT (g : Ghost) : Dhcp.IPv4 × Bool × List Dhcp.IPv4 × List Dhcp.Message :=
  (g.lastDst, g.broadcastTried, g.noReuse, g.offers)

/-- A stage as a triple. -/
def sT (st : Stage (Client B M V D W S OFFERS OUT)) :
    Client B M V D W S OFFERS OUT × Option Dhcp.ClientEvent × Client B M V D W S OFFERS OUT :=
  (st.before, st.event, st.after)

/-- A step of the trace with its stage as a triple. -/
def pT (p : Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)) :
    Dhcp.ClientRunStep ×
      (Client B M V D W S OFFERS OUT × Option Dhcp.ClientEvent × Client B M V D W S OFFERS OUT) :=
  (p.1, sT p.2)

theorem state_eq (c : Client B M V D W S OFFERS OUT) (g : Ghost) :
    stateOf asRef inst c g = clState asRef inst c (gT g) := rfl

theorem outs_eq (c c' : Client B M V D W S OFFERS OUT) (s : Dhcp.ClientState) (e : Dhcp.ClientEvent) :
    outsOf c.config (valsOf inst c) s e (sendsIn c c') =
      clOuts c.config (clVals inst c) s e (clSends c c' OUT) := rfl

theorem ghost_eq (g : Ghost) (s : Dhcp.ClientState) (e : Dhcp.ClientEvent)
    (c' : Client B M V D W S OFFERS OUT)
    (out : List (Dhcp.ClientSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest)) :
    gT (ghostNext g s e c' out) = clGhostNext (gT g) s e c' out := rfl

theorem steps_eq (ss : List (Stage (Client B M V D W S OFFERS OUT))) (g : Ghost) :
    ((stepsOf asRef inst g ss).1.map pT, gT (stepsOf asRef inst g ss).2) =
      clSteps (Client B M V D W S OFFERS OUT) asRef inst OUT (gT g) (ss.map sT) := by
  induction ss generalizing g with
  | nil => rfl
  | cons st rest ih =>
    obtain ⟨b, ev, a⟩ := st
    cases ev with
    | none => exact ih g
    | some e =>
      have ih' := ih (ghostNext g (stateOf asRef inst b g) e a
        (outsOf b.config (valsOf inst b) (stateOf asRef inst b g) e (sendsIn b a)))
      exact congrArg (fun p => (pT (_, ⟨b, some e, a⟩) :: p.1, p.2)) ih'

theorem trace_eq (stages : Nat → List (Stage (Client B M V D W S OFFERS OUT))) (k : Nat) :
    ((traceOf asRef inst stages k).1.map pT, gT (traceOf asRef inst stages k).2) =
      clTrace (Client B M V D W S OFFERS OUT) asRef inst OUT (fun i => (stages i).map sT) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ← ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← steps_eq]
    simp [traceOf]

theorem trace_fst (stages : Nat → List (Stage (Client B M V D W S OFFERS OUT))) (k : Nat) :
    (clTrace (Client B M V D W S OFFERS OUT) asRef inst OUT (fun i => (stages i).map sT) k).1 =
      (traceOf asRef inst stages k).1.map pT := by
  rw [← trace_eq]

theorem src_eq (entropy : E) (tr : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) :
    srcOf EInst entropy tr = clSrc EInst entropy (tr.map pT) := by
  unfold srcOf
  congr 1
  · funext i
    rw [List.getElem?_map]
    cases tr[i]? <;> rfl
  · funext start count
    have hm : (tr.map pT).map (·.1) = tr.map (·.1) := by
      rw [List.map_map]; rfl
    rw [List.length_map, hm]
    unfold contextAt
    cases (List.range tr.length).find? _ with
    | none => rfl
    | some j =>
      dsimp only
      rw [List.getElem?_map]
      cases tr[j]? <;> rfl

theorem pumped_eq (entropy : E) {fuel : Nat} {c c' : Client B M V D W S OFFERS OUT}
    {rest : List (Stage (Client B M V D W S OFFERS OUT))}
    (h : Pumped asRef cl inst EInst entropy fuel c c' rest) :
    clPumped (Client B M V D W S OFFERS OUT) asRef cl inst EInst entropy fuel c c' (rest.map sT) := by
  induction h with
  | spent c => exact ⟨rfl, rfl⟩
  | idle fuel c hf => exact Or.inl ⟨hf, rfl, rfl⟩
  | fired fuel c c₁ c' rest t ht hf _ ih =>
    exact Or.inr ⟨t, c₁, rest.map sT, ⟨ht, hf, ih, rfl⟩⟩

end Views

end ClientViews

open ClientViews

/-- `MeetsRfc` for every memory, entropy and payload type is the
written-out statement. -/
theorem client_rfc_of_meets
    (h : ∀ {B M V D W S E : Type} {OFFERS OUT : Usize}
      (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
      (inst : Memory M V D W S) (EInst : Entropy E),
      MeetsRfc (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst) :
    clRunsRfc Client.step := by
  intro B M V D W S E OFFERS OUT asRef cl inst EInst hs hv hcl
  obtain ⟨hrand, hrun⟩ := h (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst hs hv hcl
  intro config arenas c0 hnew entropy n st act obs h0 hstep htime hbuilt
  obtain ⟨stages, hst, hok, hdue⟩ := hrun config arenas c0 hnew entropy n st act obs h0 hstep
    htime hbuilt
  refine ⟨hrand, fun i => (stages i).map sT, fun i hi => ?_, ?_⟩
  · have h := hst i hi
    dsimp only
    generalize act i = a at h ⊢
    rcases h with ⟨hu, h1, h2⟩ | h
    · left
      refine ⟨?_, by rw [h1]; rfl, h2⟩
      cases a <;> exact hu
    · right
      cases a with
      | Tick ms =>
        obtain ⟨ho, n, rest, ⟨hn, hp, h3⟩⟩ := h
        exact ⟨{ st i with now := n }, none, rest.map sT, ⟨⟨ho, rfl, hn, rfl⟩,
          pumped_eq asRef cl inst EInst entropy hp, by rw [h3]; rfl⟩⟩
      | Receive m =>
        obtain ⟨ho, c₁, rest, ⟨hi', hp, h3⟩⟩ := h
        exact ⟨c₁, _, rest.map sT, ⟨⟨ho, hi', rfl⟩, pumped_eq asRef cl inst EInst entropy hp,
          by rw [h3]; rfl⟩⟩
      | Probe addr r =>
        obtain ⟨ho, hl, c₁, ⟨rest, hb, hp, h3⟩⟩ := h
        exact ⟨c₁, _, rest.map sT, ⟨⟨ho, hl, hb, rfl⟩, pumped_eq asRef cl inst EInst entropy hp,
          by rw [h3]; rfl⟩⟩
      | Command cmd =>
        obtain ⟨ho, c₁, rest, ⟨hc, hp, h3⟩⟩ := h
        exact ⟨c₁, _, rest.map sT, ⟨⟨ho, hc, rfl⟩, pumped_eq asRef cl inst EInst entropy hp,
          by rw [h3]; rfl⟩⟩
      | Drain =>
        obtain ⟨ho, q, x, ⟨ra, rest, hq, ⟨hp, h3⟩⟩⟩ := h
        exact ⟨{ st i with outputs := q, release_ahead := ra }, none, rest.map sT,
          ⟨⟨ho, rfl, x, ⟨hq, rfl⟩⟩, pumped_eq asRef cl inst EInst entropy hp, by rw [h3]; rfl⟩⟩
  · dsimp only
    have hmap : ∀ k, ((traceOf asRef inst stages k).1.map pT).map (·.1) =
        (traceOf asRef inst stages k).1.map (·.1) := fun k => by rw [List.map_map]; rfl
    have hok' := hok
    have hdue' := hdue
    rw [src_eq] at hok' hdue'
    simp only [hmap] at hok' hdue'
    simp only [trace_fst, hmap]
    exact ⟨hok', hdue'⟩

/-- The client's top theorem, stated against the RFC spec alone: every run
of the translated client from `Builder::build_in`, for every builder it
accepts, every lawful memory and every entropy source, is cut into stages
whose trace `Dhcp.ClientRunOk` allows, and after every call no deadline of
the spec is overdue. -/
theorem client_meets_rfc_rfc : clRunsRfc Client.step :=
  client_rfc_of_meets (fun asRef cl inst EInst => DhcpClientTop.client_meets_rfc asRef cl inst EInst)

#print axioms client_meets_rfc_rfc

end DhcpEngineRfc
