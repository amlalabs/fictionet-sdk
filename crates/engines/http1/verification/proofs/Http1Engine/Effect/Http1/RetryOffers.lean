import Http1Engine.Effect.Http1.Insert
import Table

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- One byte of head room remains even after joining the lines with commas. -/
def OfferFits (limit : Usize) (req : RequestFacts) : Prop :=
  ∀ offer, req.upgrade = some offer → offer.val.length < limit.val

/-- Keep the bound on every row, since any pending row may become the oldest. -/
def Offers (limit : Usize) (t : fictionet_core.table.Table U64 (Exchange H) PENDING) : Prop :=
  ∀ (i : Nat) (key : U64) (ex : Exchange H), t.rows.val[i]? = some (some (key, ex)) → OfferFits limit ex.request

namespace Offers

theorem frame (same : next.exchanges = s.exchanges) (held : Offers HEAD s.exchanges) :
    Offers HEAD next.exchanges := same.symm ▸ held

variable {t t' : fictionet_core.table.Table U64 (Exchange H) PENDING}

theorem empty (made : fictionet_core.table.Table.new U64 (Exchange H) PENDING = ok t) :
    Offers HEAD t := by
  obtain ⟨_, run, rows⟩ := TableProofs.new_spec U64 (Exchange H) PENDING
  cases Result.ok_injective (run.symm.trans made)
  intro i key ex row
  simp [rows, List.getElem?_replicate] at row

theorem insert {key result} {ex : Exchange H} (fresh : OfferFits HEAD ex.request)
    (run : fictionet_core.table.Table.insert t key ex = ok (result, t')) (held : Offers HEAD t) :
    Offers HEAD t' := by
  obtain ⟨_, _, add, post⟩ := TableProofs.insert_spec t key ex
  cases Result.ok_injective (run.symm.trans add)
  split at post
  · rw [post.2]; exact held
  · obtain ⟨_, _, _, rows⟩ := post
    intro i k x row
    rw [rows, List.getElem?_set] at row
    split at row
    · split at row <;> cases row
      exact fresh
    · exact held _ _ _ row

theorem remove {index result}
    (run : fictionet_core.table.Table.remove t index = ok (result, t')) (held : Offers HEAD t) :
    Offers HEAD t' := by
  obtain ⟨_, drop, rows⟩ := TableProofs.remove_spec t index
  cases Result.ok_injective (run.symm.trans drop)
  intro i k x row
  rw [rows, List.getElem?_set] at row
  split at row
  · split at row <;> cases row
  · exact held _ _ _ row

theorem record {i old back req} (fits : OfferFits HEAD req)
    (run : fictionet_core.table.Table.get_mut t i = ok (old, back)) (held : Offers HEAD t) :
    Offers HEAD (old.elim (back none) (fun ex => back (some { ex with request := req }))) := by
  obtain ⟨write, read, rows⟩ := TableProofs.get_mut_spec t i
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans read))
  intro j key ex row
  cases old <;> simp only [Option.elim, rows, List.getElem?_modify] at row
  all_goals
    split at row
    · cases val : t.rows.val[j]? with
      | none => simp [val] at row
      | some entry =>
        cases entry with
        | none => simp [val, TableProofs.putValue] at row
        | some pair =>
          obtain ⟨k, x⟩ := pair
          simp [val, TableProofs.putValue] at row
          obtain ⟨rfl, rfl⟩ := row
          first | exact fits | exact held _ _ _ val
    · simp at row
      exact held _ _ _ row

end Offers
end Http1EnginePorts
