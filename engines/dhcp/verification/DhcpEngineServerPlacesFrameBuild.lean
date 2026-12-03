import DhcpEngineServerPlacesFrame

/-! # Building the places changes only the places arena

`Server::build_places` (`engines/dhcp/src/server/upkeep.rs`), which
`Server::new` runs on the server it restores, writes only `arenas.places`:
every other field of the server is as it was (`PlacesOnly`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerPlacesFrame

namespace DhcpServerPlacesFrameBuild

variable {M B O D Pl J : Type}

private theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {t : β}
    (h : (x >>= f) = ok t) : ∃ a, x = ok a ∧ f a = ok t := by
  cases x with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => simp [vis_not_ok] at h
  | div => simp at h

theorem build_places_frame (inst : server.Memory M B O D Pl J) (s s' : server.Server M B O D Pl J)
    (h : server.upkeep.Server.build_places inst s = ok s') : PlacesOnly s s' := by
  unfold server.upkeep.Server.build_places at h
  obtain ⟨⟨_, back⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, back1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨s3, -, h⟩ := bind_eq_ok h
  refine ⟨back1 s3, ?_⟩
  have h' : (ok { s with arenas := { s.arenas with places := back1 s3 } } :
      Result (server.Server M B O D Pl J)) = ok s' := h
  rw [ok.injEq] at h'
  exact h'.symm

end DhcpServerPlacesFrameBuild
