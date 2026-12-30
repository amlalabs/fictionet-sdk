import DhcpEngine.Effect.Returns.Offers
import DhcpEngine.Effect.Returns.Fallback
import DhcpEngine.Effect.Client.CoveredCodes
import DhcpEngine.Effect.Client.CodesAdd

/-! # Scanning explicit and default parameters always finishes -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}


open fictionet_proto_dhcp

variable (payload : Total read.as_ref) (idx : dhcp.Index) (m : Received B) (vendor : Bool)
include payload

private theorem cover_returns (cs : Codes) (sc : Slice U8) (code : U8) :
    Returns (cover read cs idx sc m vendor code) := by
  rw [cover, DhcpIndex.has_spec, bind_ok]
  split
  · obtain ⟨⟨b, out⟩, run⟩ := parameter_in_returns payload idx sc m code
    obtain ⟨new, add⟩ := codes_add_ok cs code
    cases b <;> simp [run, add, Returns]
  · exact ⟨_, rfl⟩

private theorem explicit_returns (xs sc : Slice U8) (cs : Codes) (i : Usize) :
    Returns (covered_codes_loop0 read xs idx sc m vendor cs i) := by
  rw [covered_codes_loop0]
  split
  next more =>
    have lt : i.val < xs.val.length := more
    obtain ⟨⟨new, out⟩, run⟩ := cover_returns payload idx m vendor cs sc (xs.val[i.val]'lt)
    obtain ⟨j, inc, jv⟩ := index_next xs i more
    simp only [DhcpEncode.slice_idx xs i lt, run, inc, bind_ok, uncurry_apply_pair]
    exact explicit_returns xs out new j
  · exact ⟨_, rfl⟩
termination_by xs.val.length - i.val
decreasing_by scalar_tac

private theorem host_returns (host : Codes) (sc : Slice U8) (cs : Codes) (i : Usize) :
    Returns (covered_codes_loop1 read host idx sc m vendor cs i) := by
  rw [covered_codes_loop1, catalog_lift, bind_ok]
  dsimp only
  split
  next more =>
    have sz := catalog_slice_len
    obtain ⟨code, get, -⟩ := Library.ok_of_spec (Array.index_usize_spec CATALOG i (by scalar_tac))
    obtain ⟨j, inc, jv⟩ := index_next CATALOG.to_slice i more
    rw [get, bind_ok, DhcpServerHostReq.codes_has_spec, bind_ok]
    split
    · obtain ⟨⟨new, out⟩, run⟩ := cover_returns payload idx m vendor cs sc code
      simp only [run, inc, bind_ok, uncurry_apply_pair]
      exact host_returns host out new j
    · simp only [inc, bind_ok, uncurry_apply_pair]
      exact host_returns host sc cs j
  · exact ⟨_, rfl⟩
termination_by 8 - i.val
decreasing_by all_goals scalar_tac

theorem covered_returns (xs : Slice U8) (host : Codes) (sc : Slice U8) :
    Returns (covered_codes read xs host idx sc m vendor) := by
  obtain ⟨⟨out, cs⟩, run⟩ := explicit_returns payload idx m vendor xs sc Codes.NONE 0#usize
  simp only [covered_codes, run, bind_ok, uncurry_apply_pair]
  exact host_returns payload idx m vendor host out cs 0#usize

end DhcpReturns
