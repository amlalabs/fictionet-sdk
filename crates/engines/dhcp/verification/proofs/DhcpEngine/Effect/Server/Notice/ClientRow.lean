import DhcpEngine.Lemmas.Server.Lib

/-! # `notice::State::client_row`, the one place proofs read it

`client_row request interface`: no row when the request's network
(`receive::net_of`) is on no pool (`config::pool_of`) or its client
identifier is longer than a key keeps (`KEY_BYTES_MAX`); else the client's
row of the bindings (`table::binding_for`) under its key (`Request::key`).

Form: branching (three outcomes). `ClientRowRun` has one constructor per
outcome and `client_row_effect` is the iff; `client_row_none` and
`client_row_long` build a run, and `client_row_find` states the third
outcome as an equation with `binding_for`'s answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerNotice

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `client_row`, one constructor per outcome. -/
inductive ClientRowRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) : Option Usize → Prop
  /-- The network is on no pool: no row. -/
  | no_pool {x : U32} (net : server.receive.net_of r iface = ok x)
      (pool : server.config.pool_of config.pools x = ok none) :
      ClientRowRun inst s config r iface none
  /-- The client identifier is longer than a key keeps: no row. -/
  | long {x : U32} {p : Usize} (net : server.receive.net_of r iface = ok x)
      (pool : server.config.pool_of config.pools x = ok (some p))
      (tooLong : r.client_id.length > server.KEY_BYTES_MAX) :
      ClientRowRun inst s config r iface none
  /-- The row `binding_for` finds under the client's key on pool row `p`. -/
  | find {x : U32} {p : Usize} {sj : Slice U8} {k : server.Key} {sb : Slice server.Binding}
      {row : Option Usize}
      (net : server.receive.net_of r iface = ok x)
      (pool : server.config.pool_of config.pools x = ok (some p))
      (fits : ¬ r.client_id.length > server.KEY_BYTES_MAX)
      (joined : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_JoinedSliceU8Inst
        s.joined = ok sj)
      (key : server.request.Request.key r sj = ok k)
      (bindings : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
        s.bindings = ok sb)
      (found : server.table.binding_for sb s.bindings_len p k = ok row) :
      ClientRowRun inst s config r iface row

/-- `client_row` of a client on pool row `p`: its row of the bindings. -/
theorem client_row_find (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) {x : U32} {p : Usize} {sj : Slice U8}
    {k : server.Key} {sb : Slice server.Binding}
    (hx : server.receive.net_of r iface = ok x)
    (ho : server.config.pool_of config.pools x = ok (some p))
    (hl : ¬ r.client_id.length > server.KEY_BYTES_MAX)
    (hj : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_JoinedSliceU8Inst
      s.joined = ok sj)
    (hk : server.request.Request.key r sj = ok k)
    (hb : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      s.bindings = ok sb) :
    server.notice.State.client_row inst s config r iface =
      server.table.binding_for sb s.bindings_len p k := by
  unfold server.notice.State.client_row
  rw [hx, bind_ok, ho, bind_ok]
  simp only [hl, ↓reduceIte, hj, bind_ok, hk, hb]

/-- The effect lemma of `notice::State::client_row`. -/
theorem client_row_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) (row : Option Usize) :
    server.notice.State.client_row inst s config r iface = ok row ↔ ClientRowRun inst s config r
        iface row := by
  constructor
  · intro h
    unfold server.notice.State.client_row at h
    obtain ⟨x, hx, h⟩ := bind_ok_iff.1 h
    obtain ⟨o, ho, h⟩ := bind_ok_iff.1 h
    cases o with
    | none => cases ok_inj h; exact .no_pool hx ho
    | some p =>
      simp only at h
      by_cases hl : r.client_id.length > server.KEY_BYTES_MAX
      · simp only [hl, ↓reduceIte] at h
        cases ok_inj h; exact .long hx ho hl
      · simp only [hl, ↓reduceIte] at h
        obtain ⟨sj, hj, h⟩ := bind_ok_iff.1 h
        obtain ⟨k, hk, h⟩ := bind_ok_iff.1 h
        obtain ⟨sb, hb, h⟩ := bind_ok_iff.1 h
        exact .find hx ho hl hj hk hb h
  · intro hr
    cases hr with
    | no_pool hx ho =>
      unfold server.notice.State.client_row
      rw [hx, bind_ok, ho, bind_ok]
    | long hx ho hl =>
      unfold server.notice.State.client_row
      rw [hx, bind_ok, ho, bind_ok]
      simp only [hl, ↓reduceIte]
    | find hx ho hl hj hk hb hf =>
      rw [client_row_find inst s config r iface hx ho hl hj hk hb, hf]

/-- `client_row` of a network on no pool. -/
theorem client_row_none (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) {x : U32}
    (hx : server.receive.net_of r iface = ok x)
    (ho : server.config.pool_of config.pools x = ok none) :
    server.notice.State.client_row inst s config r iface = ok none :=
  (client_row_effect inst s config r iface none).mpr (.no_pool hx ho)

/-- `client_row` of a client identifier longer than a key keeps. -/
theorem client_row_long (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) {x : U32} {p : Usize}
    (hx : server.receive.net_of r iface = ok x)
    (ho : server.config.pool_of config.pools x = ok (some p))
    (hl : r.client_id.length > server.KEY_BYTES_MAX) :
    server.notice.State.client_row inst s config r iface = ok none :=
  (client_row_effect inst s config r iface none).mpr (.long hx ho hl)

end DhcpServerNotice
