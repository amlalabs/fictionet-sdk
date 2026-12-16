import FictionetLayerUdp
import Library

/-! # Effect of `Udp::bind_row`, `Udp::bind_at` and `Udp::bind`

`BindRowRun`: the socket written by `bind_row`, at the row it is given.
`BindAtRun`: every run of `bind_at`, its refusals in native order and the
row it writes. `BindRun`: `bind` is `bind_at` on the first free row. The only
proofs that unfold the three. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open fictionet_interface_datagrams_with_ports (BindRequest BindOutcome)

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The layer once an ephemeral port was drawn: the next draw reads the next
block. -/
abbrev drewPort (s : Udp X M P R AD) : Udp X M P R AD :=
  { s with ephemeral_binds := core.num.U64.wrapping_add s.ephemeral_binds 1#u64 }

/-- The runs of `bind_row` on the row `at_`. -/
inductive BindRowRun (s : Udp X M P R AD) (at_ : Usize) (req : BindRequest) :
    BindOutcome → Udp X M P R AD → Prop
  /-- There is no socket at the row. -/
  | missing {back : Option (Socket M P) → R}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (none, back)) :
      BindRowRun s at_ req (.Refused .TableFull) { s with rows := back none }
  /-- The socket is bound, its sources are checked, and it is written back. -/
  | wrote {back : Option (Socket M P) → R} {sock bound checked : Socket M P}
      {outcome : BindOutcome}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (some sock, back))
      (bind : Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock req = ok (outcome, bound))
      (check : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst bound s.source4 s.source6
        s.addresses = ok checked) :
      BindRowRun s at_ req outcome { s with rows := back (some checked) }

/-- The runs of `bind_row` are its answers. -/
theorem bind_row_effect (s s' : Udp X M P R AD) (at_ : Usize) (req : BindRequest)
    (outcome : BindOutcome) :
    Udp.bind_row mem s at_ req = ok (outcome, s') ↔ BindRowRun mem s at_ req outcome s' := by
  constructor
  · intro run
    unfold Udp.bind_row at run
    obtain ⟨⟨o, back⟩, row, run⟩ := Library.bind_ok_inv run
    rcases o with _ | sock
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact .missing row
    · obtain ⟨⟨o, bound⟩, bind, run⟩ := Library.bind_ok_inv run
      obtain ⟨checked, check, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact .wrote row bind check
  · intro run
    unfold Udp.bind_row
    cases run with
    | missing row => simp [row]
    | wrote row bind check => simp [row, bind, check]

/-- The runs of `bind_at` on the row `at_`, its checks in native order. -/
inductive BindAtRun (s : Udp X M P R AD) (at_ : Usize) (req : BindRequest) :
    BindOutcome → Udp X M P R AD → Prop
  /-- The request can be no receive port of this host. -/
  | invalid {why : fictionet_interface_datagrams_with_ports.BindRefusal}
      (refused : Udp.bind_invalid mem s req = ok (some why)) : BindAtRun s at_ req (.Refused why) s
  /-- There is no socket at the row. -/
  | missing (valid : Udp.bind_invalid mem s req = ok none)
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok none) :
      BindAtRun s at_ req (.Refused .TableFull) s
  /-- The socket at the row is bound. -/
  | occupied {sock : Socket M P} (valid : Udp.bind_invalid mem s req = ok none)
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock))
      (bound : sock.port ≠ 0#u16) : BindAtRun s at_ req (.Refused .TableFull) s
  /-- Port zero, and no ephemeral port is free. -/
  | noPort {sock : Socket M P} {rand : U32} (valid : Udp.bind_invalid mem s req = ok none)
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock))
      (free : sock.port = 0#u16) (zero : req.port = 0#u16)
      (draw : ephemeral_draw s.ephemeral_key s.ephemeral_binds = ok rand)
      (select : Udp.select_ephemeral mem (drewPort s) req.address req.remote rand = ok none) :
      BindAtRun s at_ req (.Refused .NoEphemeralPort) (drewPort s)
  /-- Port zero: the ephemeral port drawn is bound at the row. -/
  | drawn {sock : Socket M P} {rand : U32} {port : U16} {outcome : BindOutcome}
      {s' : Udp X M P R AD} (valid : Udp.bind_invalid mem s req = ok none)
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock))
      (free : sock.port = 0#u16) (zero : req.port = 0#u16)
      (draw : ephemeral_draw s.ephemeral_key s.ephemeral_binds = ok rand)
      (select : Udp.select_ephemeral mem (drewPort s) req.address req.remote rand = ok (some port))
      (write : BindRowRun mem (drewPort s) at_ { req with port := port } outcome s') :
      BindAtRun s at_ req outcome s'
  /-- A bound socket overlaps the port asked for. -/
  | inUse {sock : Socket M P} (valid : Udp.bind_invalid mem s req = ok none)
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock))
      (free : sock.port = 0#u16) (named : req.port ≠ 0#u16)
      (overlap : Udp.port_overlaps mem s req = ok true) : BindAtRun s at_ req (.Refused .InUse) s
  /-- The port asked for is bound at the row. -/
  | named {sock : Socket M P} {outcome : BindOutcome} {s' : Udp X M P R AD}
      (valid : Udp.bind_invalid mem s req = ok none)
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock))
      (free : sock.port = 0#u16) (named : req.port ≠ 0#u16)
      (apart : Udp.port_overlaps mem s req = ok false)
      (write : BindRowRun mem s at_ req outcome s') : BindAtRun s at_ req outcome s'

/-- The runs of `bind_at` are its answers. -/
theorem bind_at_effect (s s' : Udp X M P R AD) (at_ : Usize) (req : BindRequest)
    (outcome : BindOutcome) :
    Udp.bind_at mem s at_ req = ok (outcome, s') ↔ BindAtRun mem s at_ req outcome s' := by
  constructor
  · intro run
    unfold Udp.bind_at at run
    obtain ⟨o, invalid, run⟩ := Library.bind_ok_inv run
    rcases o with _ | why
    swap
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact .invalid invalid
    obtain ⟨o, row, run⟩ := Library.bind_ok_inv run
    rcases o with _ | sock
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact .missing invalid row
    by_cases free : sock.port = 0#u16
    swap
    · simp only [bne_iff_ne.mpr free, ↓reduceIte] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact .occupied invalid row free
    simp only [free, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
    by_cases zero : req.port = 0#u16
    · simp only [zero, ↓reduceIte, lift, Std.bind_ok] at run
      obtain ⟨rand, draw, run⟩ := Library.bind_ok_inv run
      obtain ⟨o, select, run⟩ := Library.bind_ok_inv run
      rcases o with _ | port
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact .noPort invalid row free zero draw select
      · exact .drawn invalid row free zero draw select ((bind_row_effect mem _ _ _ _ _).mp run)
    · simp only [zero, ↓reduceIte] at run
      obtain ⟨b, overlap, run⟩ := Library.bind_ok_inv run
      cases b
      · exact .named invalid row free zero overlap
          ((bind_row_effect mem _ _ _ _ _).mp (by simpa using run))
      · simp only [↓reduceIte] at run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact .inUse invalid row free zero overlap
  · intro run
    unfold Udp.bind_at
    cases run with
    | invalid refused => simp [refused]
    | missing valid row => simp [valid, row]
    | occupied valid row bound =>
      simp only [valid, Std.bind_ok, row, bne_iff_ne.mpr bound, ↓reduceIte]
    | noPort valid row free zero draw select => simp [valid, row, free, zero, draw, lift, select]
    | drawn valid row free zero draw select write =>
      simp [valid, row, free, zero, draw, lift, select, (bind_row_effect mem _ _ _ _ _).mpr write]
    | inUse valid row free named overlap => simp [valid, row, free, named, overlap]
    | named valid row free named apart write =>
      simp [valid, row, free, named, apart, (bind_row_effect mem _ _ _ _ _).mpr write]

/-- The handle a bind on the row `at_` answers with: the row, once bound. -/
def boundHandle (at_ : Usize) : BindOutcome → Option Usize
  | .Bound _ => some at_
  | .Refused _ => none

/-- The runs of `bind`: `bind_at` on the first free row. -/
inductive BindRun (s : Udp X M P R AD) (req : BindRequest) :
    fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage → Udp X M P R AD → Prop
  /-- Every socket is bound. -/
  | full (scan : Udp.find_free_row mem s = ok none) :
      BindRun s req (.Bound (.Refused .TableFull) none) s
  /-- `free` is the first unbound socket. -/
  | first {free : Usize} {outcome : BindOutcome} {s' : Udp X M P R AD}
      (scan : Udp.find_free_row mem s = ok (some free))
      (run : Udp.bind_at mem s free req = ok (outcome, s')) :
      BindRun s req (.Bound outcome (boundHandle free outcome)) s'

/-- The runs of `bind` are its answers. -/
theorem bind_effect (s s' : Udp X M P R AD) (req : BindRequest)
    (answer : fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage) :
    Udp.bind mem s req = ok (answer, s') ↔ BindRun mem s req answer s' := by
  constructor
  · intro run
    unfold Udp.bind at run
    obtain ⟨o, scan, run⟩ := Library.bind_ok_inv run
    rcases o with _ | free
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact .full scan
    · obtain ⟨⟨outcome, next⟩, bind, run⟩ := Library.bind_ok_inv run
      cases outcome <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run) <;>
        exact .first scan bind
  · intro run
    unfold Udp.bind
    cases run with
    | full scan => simp [scan]
    | first scan run =>
      rename_i outcome
      cases outcome <;> simp [scan, run, boundHandle]

end UdpLayerSim
