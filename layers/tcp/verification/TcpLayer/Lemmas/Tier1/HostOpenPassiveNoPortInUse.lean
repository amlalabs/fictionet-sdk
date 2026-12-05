import FictionetLayerTcp
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Open.Helpers

/-! # A passive OPEN never refuses with `PortInUse`

Several passive OPENs may listen on one port and address (#307): the
refusals `Tcp.host_open_passive` gives come from the row it opens (no row,
not CLOSED, not reusable), never from other rows. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTier1

variable {M Bf Rn Rw Ow : Type}

theorem tcp_error_of_port_in_use {e : user.CallError}
    (h : tcp_error_of e = ok .PortInUse) : e = .PortInUse := by
  cases e <;> simp [tcp_error_of] at h ⊢

theorem open_passive_err_ne_port_in_use {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (port : U16) (bound : conn.Bound) (generation : U64)
    {e : user.CallError} {c' : conn.Conn B E}
    (h : user.Conn.open_passive bR bM eR eM c port bound generation = ok (.Err e, c')) :
    e ≠ .PortInUse := by
  obtain ⟨r, row', run, closed, listen, four⟩ :=
    TcpLayerTopHandshakeConnSpecs.open_passive_spec bR bM eR eM c port bound generation
  rw [run] at h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
  cases hs : c.state with
  | Closed => cases (closed hs).result
  | Listen => intro hp; have := (listen hs).1; rw [hp] at this; cases this
  | _ =>
    intro hp
    have := (four (by rw [hs]; trivial)).1
    rw [hp] at this; cases this

theorem host_open_passive_not_port_in_use (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (row : Usize) (port : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound)
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer} {s' : Tcp M Bf Rn Rw Ow}
    (h : Tcp.host_open_passive mem s row port bound = ok (answer, s')) :
    answer ≠ .Refused .PortInUse := by
  intro hp
  subst hp
  unfold Tcp.host_open_passive at h
  obtain ⟨b, hb⟩ : ∃ b, bound_of bound = ok b := by cases bound <;> exact ⟨_, rfl⟩
  rw [hb, bind_ok] at h
  obtain ⟨o, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  cases o with
  | none => simp at h
  | some conn =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨oref, href, -, href_ne⟩ := TcpLayerTopHandshakeOpen.open_passive_refusal_spec conn
    rw [href, bind_ok] at h
    cases oref with
    | some e =>
      obtain ⟨te, hte, rest⟩ := TcpLayerScoreboard.bind_ok_inv h
      have := (Prod.mk.inj (Result.ok_injective rest)).1
      cases this
      exact href_ne e rfl (tcp_error_of_port_in_use hte)
    | none =>
      simp only at h
      obtain ⟨b2, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      cases b2 with
      | false => simp at h
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨s1, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
        obtain ⟨generation, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
        obtain ⟨pair, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
        rcases pair with ⟨o2, back⟩
        cases o2 with
        | none => simp at h
        | some conn1 =>
          obtain ⟨res, hop, h⟩ := TcpLayerScoreboard.bind_ok_inv h
          rcases res with ⟨r, conn2⟩
          cases r with
          | Ok _ => simp at h
          | Err e =>
            obtain ⟨te, hte, rest⟩ := TcpLayerScoreboard.bind_ok_inv h
            have := (Prod.mk.inj (Result.ok_injective rest)).1
            cases this
            exact open_passive_err_ne_port_in_use _ _ _ _ conn1 port b generation hop
              (tcp_error_of_port_in_use hte)

end TcpLayerTier1
