import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Record.Clause.Host
import UdpLayer.Record.Build.BindRequest
import UdpLayer.Record.Build.ReceivePort

/-! # Bind keeps `Sim`

`bind_sim`: a bind the layer admits (a socket is free) is `rfc/udp`'s bind
rule, and keeps `Sim`; for port zero the ephemeral port it draws is the one
`rfc/udp`'s draw gives (`bind_ephemeral_sim`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))

/-- The bind loop's refusal at `j`: from `at'` on and below `count`, the
socket at `j` is bound to a receive port that overlaps `req`'s, and the loop
refuses with `InUse`. -/
structure LoopClash (t : R) (req : fictionet_interface_datagrams_with_ports.BindRequest)
    (at' count j : Usize)
    (r : fictionet_interface_datagrams_with_ports.BindOutcome × Option Usize × R) : Prop where
  /-- `j` is at or after where the scan starts. -/
  scanned : at'.val ≤ j.val
  /-- `j` is a row. -/
  below : j.val < count.val
  /-- The socket at `j` clashes with `req`. -/
  clash : Clash rowsI t req j
  /-- The loop refuses with `InUse`. -/
  refused : r = (.Refused .InUse, none, t)

/-- What binding into one free row goes through: the row's socket `sock` and
its write-back `back`, `Socket.bind`'s outcome `outcome` and socket `bound`,
and the socket after the source check `checked`. -/
structure BindTrace where
  sock : Socket M P
  back : Option (Socket M P) → R
  outcome : fictionet_interface_datagrams_with_ports.BindOutcome
  bound : Socket M P
  checked : Socket M P

/-- The bind loop binds `req` into `F`, the first free row, below `count`,
through `w`: `row_mut` hands `F`'s socket, `Socket.bind` binds it, the
addresses `A` read, the source check `chk` passes, and the loop returns the
outcome, `F` and the rows with the checked socket written back. -/
structure LoopBinds
    (chk : Socket M P → Result (Socket M P)) (t : R)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (count F : Usize)
    (w : @BindTrace M P R)
    (r : fictionet_interface_datagrams_with_ports.BindOutcome × Option Usize × R) : Prop where
  /-- `F` is a row. -/
  below : F.val < count.val
  /-- The socket at `F` is free. -/
  free : Free rowsI t F
  /-- No row before `F` is free. -/
  first : ∀ j : Usize, j.val < F.val → ¬ Free rowsI t j
  /-- `row_mut` hands `F`'s socket and its write-back. -/
  row : rowsI.row_mut t F = ok (some w.sock, w.back)
  /-- `Socket.bind` binds the socket. -/
  bind : Socket.bind refM mutM refP mutP w.sock req = ok (w.outcome, w.bound)
  /-- The source check passes. -/
  check : chk w.bound = ok w.checked
  /-- The loop returns the outcome, `F`, and the checked socket written back. -/
  result : r = (w.outcome, some F, w.back (some w.checked))

/-- Where the bind loop's scan stands on free rows before `at'`: none found
yet (`free` is `usize::MAX`), or `free` is the first free row. -/
inductive FreeSoFar {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R)
    (free at' : Usize) : Prop
  /-- No row before `at'` is free. -/
  | none (max : free = core.num.Usize.MAX) (below : ∀ j : Usize, j.val < at'.val → ¬ Free rowsI t j)
  /-- `free`, before `at'`, is the first free row. -/
  | first (lt : free.val < at'.val) (is_free : Free rowsI t free)
      (before : ∀ j : Usize, j.val < free.val → ¬ Free rowsI t j)

/-- What the bind loop returns, scanning from `at'`: a clash at some `j`; or,
with no clash from `at'` on, `TableFull` when no row is free, or `req` bound
into the first free row `F` through `w`. -/
inductive LoopOut {M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (chk : Socket M P → Result (Socket M P)) (t : R)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (at' count : Usize)
    (r : fictionet_interface_datagrams_with_ports.BindOutcome × Option Usize × R) : Prop
  /-- The socket at `j` clashes, and the loop refuses with `InUse`. -/
  | clash (j : Usize) (h : LoopClash rowsI t req at' count j r)
  /-- No clash and no free row: the loop refuses with `TableFull`. -/
  | full (no_clash : ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ¬ Clash rowsI t req j)
      (no_free : ∀ j : Usize, j.val < count.val → ¬ Free rowsI t j)
      (refused : r = (.Refused .TableFull, none, t))
  /-- No clash: `req` is bound into the first free row `F`. -/
  | binds (no_clash : ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ¬ Clash rowsI t req j)
      (F : Usize) (w : @BindTrace M P R) (h : LoopBinds refM mutM refP mutP rowsI chk t req count F w r)

/-- Shared specification for `bind_loop0`, `bind_loop1`, `bind_loop2`, and
`bind_loop3`: it refuses at the first bound socket that overlaps `req`; with
none, it binds the first free socket, or refuses with `TableFull` when every
socket row is already bound. -/
theorem bind_loop_generic
    (hRows : RowsOk rowsI)
    (t : R) (req : fictionet_interface_datagrams_with_ports.BindRequest) (count : Usize)
    (hcnt : rowsI.count t = ok count)
    (chk : Socket M P → Result (Socket M P))
    (loop : Usize → Usize →
      Result (fictionet_interface_datagrams_with_ports.BindOutcome × Option Usize × R))
    (hunfold : ∀ free at', loop free at' = do
      if at' < count then
        let o ← rowsI.row t at'
        match o with
        | none =>
          let at1 ← at' + 1#usize
          loop free at1
        | some s =>
          if s.port = 0#u16 then
            let free1 ← if free = core.num.Usize.MAX then ok at' else ok free
            let at1 ← at' + 1#usize
            loop free1 at1
          else
            let rp ← Socket.receive_port refM mutM refP mutP s
            let b ← overlaps rp req
            if b then
              ok (.Refused .InUse, none, t)
            else
              let at1 ← at' + 1#usize
              loop free at1
      else
        let (o, back) ← rowsI.row_mut t free
        match o with
        | none => ok (.Refused .TableFull, none, back none)
        | some s =>
          let (outcome, s1) ← Socket.bind refM mutM refP mutP s req
          let s2 ← chk s1
          ok (outcome, some free, back (some s2)))
    (hchk : ∀ F s0, F.val < count.val → rowsI.row t F = ok (some s0) → s0.port = 0#u16 →
      ∀ o s1, Socket.bind refM mutM refP mutP s0 req = ok (o, s1) →
        ∃ s2, chk s1 = ok s2) :
    ∀ (k : Nat) (at' free : Usize), count.val - at'.val = k → at'.val ≤ count.val →
      FreeSoFar rowsI t free at' →
      ∃ r, Returns (loop free at') r (LoopOut refM mutM refP mutP rowsI chk t req at' count r) := by
  intro k
  induction k with
  | zero =>
    intro at' free hk hle hfree
    have hat : ¬ at' < count := by scalar_tac
    obtain ⟨o, back, hrowAt⟩ := hRows.law.agree t free
    have hro := hrowAt.row
    have hrm := hrowAt.row_mut
    cases hfree with
    | none hmax hnone =>
      have hno : o = none := by
        have hle_max : count.val ≤ free.val := by rw [hmax, max_val]; scalar_tac
        have hnone' := hRows.past t count free hcnt hle_max
        rw [hro, Result.ok.injEq] at hnone'
        exact hnone'
      subst hno
      have hback := hRows.none_back t free back hrm
      refine ⟨(.Refused .TableFull, none, t),
        { returns := ?_, after := .full (fun j h1 h2 => by omega) (fun j hj => hnone j (by omega)) rfl }⟩
      rw [hunfold]
      simp [hat, hrm, hback]
    | first hlt hfr hfirst' =>
      rcases hfr with ⟨s, hs, hp0⟩
      rw [hs, Result.ok.injEq] at hro; subst hro
      obtain ⟨ob, s1, hb⟩ := socket_bind_ok refM mutM refP mutP s req
      obtain ⟨s2, hck⟩ := hchk free s (by omega) hs hp0 ob s1 hb
      refine ⟨(ob, some free, back (some s2)),
        { returns := ?_,
          after := LoopOut.binds (fun j h1 h2 => by omega) free
            ({ sock := s, back, outcome := ob, bound := s1, checked := s2 } : @BindTrace M P R)
            ({ below := (by omega),
               free := ⟨s, hs, hp0⟩,
               first := hfirst',
               row := hrm,
               bind := hb,
               check := hck,
               result := rfl }) }⟩
      rw [hunfold]
      simp [hat, hrm, hb, hck]
  | succ k ih =>
    intro at' free hk hle hfree
    have hlt : at' < count := by scalar_tac
    have hltv : at'.val < count.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
    obtain ⟨o, back, hrowAt⟩ := hRows.law.agree t at'
    have hro := hrowAt.row
    have step : ∀ (free1 : Usize) (nf : ¬ Clash rowsI t req at') (inv : FreeSoFar rowsI t free1 at1),
        ∃ r, Returns (loop free1 at1) r (LoopOut refM mutM refP mutP rowsI chk t req at' count r) := by
      intro free1 nf inv
      obtain ⟨r, hres⟩ := ih at1 free1 (by omega) (by omega) inv
      have ext : (∀ j : Usize, at1.val ≤ j.val → j.val < count.val → ¬ Clash rowsI t req j) →
          ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ¬ Clash rowsI t req j := by
        intro hnc j hj hj' hc
        by_cases e : j.val = at'.val
        · have : j = at' := UScalar.eq_of_val_eq e
          subst this
          exact nf hc
        · exact hnc j (by omega) hj' hc
      refine ⟨r, { returns := hres.returns, after := ?_ }⟩
      cases hres.after with
      | clash j hc => exact .clash j { hc with scanned := by have := hc.scanned; omega }
      | full hnc hnf heq => exact .full (ext hnc) hnf heq
      | binds hnc F w hb => exact .binds (ext hnc) F w hb
    rcases o with _ | s
    · have nf : ¬ Clash rowsI t req at' := fun ⟨s, hs, _⟩ => by rw [hro] at hs; simp at hs
      have nfr : ¬ Free rowsI t at' := fun ⟨s, hs, _⟩ => by rw [hro] at hs; simp at hs
      have inv : FreeSoFar rowsI t free at1 := by
        cases hfree with
        | none hmax hnone =>
          refine .none hmax (fun j hj => ?_)
          by_cases e : j.val = at'.val
          · have : j = at' := UScalar.eq_of_val_eq e
            subst this; exact nfr
          · exact hnone j (by omega)
        | first hl hF hfirst =>
          exact .first (by omega) hF hfirst
      obtain ⟨r, hres⟩ := step free nf inv
      refine ⟨r, { returns := ?_, after := hres.after }⟩
      rw [hunfold]
      simp only [hlt, ↓reduceIte, hro, bind_ok, hat1, hres.returns]
    · by_cases hp0 : s.port = 0#u16
      · have nf : ¬ Clash rowsI t req at' := fun ⟨s', hs, hp, _⟩ => by
          rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs; exact hp hp0
        have hfr : Free rowsI t at' := ⟨s, hro, hp0⟩
        by_cases hmx : free = core.num.Usize.MAX
        · have inv : FreeSoFar rowsI t at' at1 := by
            refine .first (by omega) hfr (fun j hj => ?_)
            cases hfree with
            | none _ hnone =>
              exact hnone j hj
            | first hl _ _ =>
              have := max_val; rw [hmx] at hl; scalar_tac
          obtain ⟨r, hres⟩ := step at' nf inv
          refine ⟨r, { returns := ?_, after := hres.after }⟩
          rw [hunfold]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hmx, hat1, hres.returns]
        · have inv : FreeSoFar rowsI t free at1 := by
            cases hfree with
            | none hmax _ =>
              exact absurd hmax hmx
            | first hl hF hfirst =>
              exact .first (by omega) hF hfirst
          obtain ⟨r, hres⟩ := step free nf inv
          refine ⟨r, { returns := ?_, after := hres.after }⟩
          rw [hunfold]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hmx, hat1, hres.returns]
      · obtain ⟨b, hb, hbv⟩ := overlaps_spec (UdpBuild.receivePort s.port (address := s.address) (remote := s.remote)) req
        have hrp : Socket.receive_port refM mutM refP mutP s = ok (UdpBuild.receivePort s.port (address := s.address) (remote := s.remote)) :=
          UdpEffect.socket_receive_port_eq refM mutM refP mutP s
        have nfr : ¬ Free rowsI t at' := fun ⟨s', hs, hp⟩ => by
          rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs; exact hp0 hp
        cases b
        · have nf : ¬ Clash rowsI t req at' := fun ⟨s', hs, _, ho⟩ => by
            rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs
            exact absurd (hbv.2 ho) (by simp)
          have inv : FreeSoFar rowsI t free at1 := by
            cases hfree with
            | none hmax hnone =>
              refine .none hmax (fun j hj => ?_)
              by_cases e : j.val = at'.val
              · have : j = at' := UScalar.eq_of_val_eq e
                subst this; exact nfr
              · exact hnone j (by omega)
            | first hl hF hfirst =>
              exact .first (by omega) hF hfirst
          obtain ⟨r, hres⟩ := step free nf inv
          refine ⟨r, { returns := ?_, after := hres.after }⟩
          rw [hunfold]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hrp, hb, hat1, hres.returns, Bool.false_eq_true]
        · refine ⟨_, { returns := ?_,
                       after := LoopOut.clash at'
                         { scanned := le_refl _, below := hltv, clash := ⟨s, hro, hp0, hbv.1 rfl⟩, refused := rfl } }⟩
          rw [hunfold]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hrp, hb]

def BindQueues (c : Cfg) (s next : Udp X M P R AD) (q : Udp.Host.Run)
    (history : List Up') (n : Usize)
    (g : Nat → List (Udp.Host.SendRequest × Option Udp.Host.Address)) : Prop :=
  next.rows = s.rows ∨
  ∃ i old new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old) ∧
    (∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows j =
      if j = i then ok (some new) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j) ∧
    new.wait_v6 = old.wait_v6 ∧ new.tx.len = old.tx.len ∧
    RowsWithSends mem c next q history n g

/-- Shared `Sim` preservation when binding a non-clashing nonzero port into free row `F`. -/
private theorem sim_bind_free
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n F : Usize} {s0 : Socket M P} {back : Option (Socket M P) → R}
    (hs : Sim mem c s q ups n)
    {g : Nat → List (Udp.Host.SendRequest × Option Udp.Host.Address)}
    (rowView : RowsWithSends mem c s q ups n g)
    (chosen : fictionet_interface_datagrams_with_ports.BindRequest)
    (out : Slice U8) (h0 : chosen.port ≠ 0#u16)
    (hFn : F.val < n.val) (hs0 : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows F = ok (some s0)) (hp0 : s0.port = 0#u16)
    (hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows F = ok (some s0, back))
    (hnc : ∀ j : Usize, j.val < n.val → ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows chosen j)
    (eb' : U64) (qeb' : Nat) (heb : eb'.val = qeb' % 2 ^ 64)
    (s1 : Socket M P) (h1p : s1.port = chosen.port) (h1a : s1.address = chosen.address)
    (h1r : s1.remote = chosen.remote) (h1rx : s1.rx = s0.rx) (h1b : s1.bootstrap = .Off)
    (wait : s1.wait_v6 = s0.wait_v6) (length : s1.tx.len = s0.tx.len)
    (h1tx : ∀ g : List (Udp.Host.SendRequest × Option Udp.Host.Address),
      (∃ es met pay, TxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c s0.tx g es met pay) →
      ∃ es met pay, TxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c s1.tx g es met pay) :
    let p := (bindOf chosen).receivePort
    p ∉ q.host.ports ∧
    Sim mem c
      ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD)
      { q with host := { q.host with ports := p :: q.host.ports }, ephemeralBinds := qeb' }
      (ups ++ [.answer (some (.Bound (.Bound (UdpBuild.receivePort chosen.port (address := chosen.address) (remote := chosen.remote))) (some F)), out)]) n
    ∧ BindQueues mem c s
      { s with rows := back (some s1), ephemeral_binds := eb' }
      { q with host := { q.host with ports := p :: q.host.ports }, ephemeralBinds := qeb' }
      (ups ++ [.answer (some (.Bound (.Bound (UdpBuild.receivePort chosen.port
        (address := chosen.address) (remote := chosen.remote))) (some F)), out)]) n g := by
  dsimp only
  set p := (bindOf chosen).receivePort with hpdef
  have hp1 : portOfSock s1 = p := by
    simp only [portOfSock, h1p, h1a, h1r, hpdef, bindOf, Udp.Host.BindRequest.receivePort]
  have hs1p : s1.port = chosen.port := h1p
  have hwrit := hRows.law.write s.rows F s0 back hrm s1
  have hcnt := hwrit.count
  have hrows := hwrit.rows
  have hslots : Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst (back (some s1)) = c.slotCount := by
    rw [udpSlotCount_row_mut mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows hs.count hs0 hrm, hs.slots]
  have hold : ∀ j : Usize, j.val < n.val → ∀ sj, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sj) →
      sj.port ≠ 0#u16 → j ≠ F := by
    intro j _ sj hsj hpj e
    subst e
    rw [hs0, Result.ok.injEq, Option.some.injEq] at hsj
    subst hsj
    exact hpj hp0
  have hnotin : p ∉ q.host.ports := by
    intro hin
    obtain ⟨j, sj, hbj, he⟩ := (hs.ports p).1 hin
    have hj := hbj.lt
    have hsj := hbj.row
    have hpj := hbj.bound
    exact hnc j hj ⟨sj, hsj, hpj, by rw [← he]; exact overlaps_refl p⟩
  have hrow' : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some s1)) j =
      if j = F then ok (some s1) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j := hrows
  obtain ⟨hg, hgn, hperm⟩ := rowView
  have hupF : handlePort (ups ++ [.answer (some (.Bound (.Bound
      (UdpBuild.receivePort chosen.port (address := chosen.address) (remote := chosen.remote))) (some F)), out)]) F = p := by
    rw [handlePort_append]; simp only [↓reduceIte]; rfl
  have hupj : ∀ j, j ≠ F → handlePort (ups ++ [.answer (some (.Bound (.Bound
      (UdpBuild.receivePort chosen.port (address := chosen.address) (remote := chosen.remote))) (some F)), out)]) j =
      handlePort ups j := by
    intro j hj; rw [handlePort_append]; simp only [show F ≠ j from fun e => hj e.symm, ↓reduceIte]
  have nextRows : RowsWithSends mem c
      { s with rows := back (some s1), ephemeral_binds := eb' }
      { q with host := { q.host with ports := p :: q.host.ports }, ephemeralBinds := qeb' }
      (ups ++ [.answer (some (.Bound (.Bound (UdpBuild.receivePort chosen.port
        (address := chosen.address) (remote := chosen.remote))) (some F)), out)]) n g := by
    refine ⟨(fun j sj hj hsj => ?_), (fun j hj hsj => ?_), hperm⟩
    · show Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c { q with host := { q.host with ports := p :: q.host.ports }, ephemeralBinds := qeb' } _ j sj (g j.val)
      rw [show ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD).rows = back (some s1) from rfl,
        hrow'] at hsj
      by_cases e : j = F
      · subst e
        rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj
        have h0' := hg j s0 hFn hs0
        refine { handle := (by rw [hupF, hs1p]; simp [h0, hp1]), rx := ?_, tx := h1tx _ h0'.tx }
        obtain ⟨es, met, pay, hrq⟩ := h0'.rx
        have hv := hrq.view
        have hcap := hrq.cap
        have hdg := hrq.datagrams
        have hes0 := hrq.unbound
        rw [← h1rx] at hv
        refine ⟨es, met, pay, { view := hv, cap := hcap, datagrams := hdg, unbound := (fun e => absurd e (by rw [hs1p]; exact h0)), held := (fun _ => ?_) }⟩
        rw [hes0 hp0, List.map_nil]
        show q.host.held.filter (fun h => decide (h.port = portOfSock s1)) = []
        rw [List.filter_eq_nil_iff]
        intro h hm e
        have := hs.heldPorts h hm
        rw [of_decide_eq_true e, hp1] at this
        exact hnotin this
      · rw [ite_eq_right e] at hsj
        exact row_congr (hg j sj hj hsj) rfl (hupj j e)
    · rw [show ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD).rows = back (some s1) from rfl,
        hrow'] at hsj
      by_cases e : j = F
      · rw [ite_eq_left e] at hsj; simp at hsj
      · rw [ite_eq_right e] at hsj
        obtain ⟨h1, h2⟩ := hgn j hj hsj
        exact ⟨h1, by rw [hupj j e]; exact h2⟩
  refine ⟨hnotin, ?_, Or.inr ⟨F, s0, s1, hs0, hrows, wait, length, nextRows⟩⟩
  refine sim_frame hs [.rows, .ephemeralBinds] [.ports, .ephemeralBinds, .handles] (by sim_same) (by sim_kept) ?_
  sim_rest
  case ephemeral => exact ⟨hs.ephemeral.1, heb⟩
  case count => exact by rw [show ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD).rows =
                        back (some s1) from rfl, hcnt, hs.count]
  case slots => exact hslots
  case ports =>
    intro p'
    show p' ∈ p :: q.host.ports ↔ _
    rw [List.mem_cons]
    constructor
    · rintro (rfl | hin)
      · exact ⟨F, s1, { lt := hFn, row := (by rw [hrow']; simp), bound := (by rw [hs1p]; exact h0) }, hp1.symm⟩
      · obtain ⟨j, sj, hbj, rfl⟩ := (hs.ports p').1 hin
        have hj := hbj.lt
        have hsj := hbj.row
        have hpj := hbj.bound
        refine ⟨j, sj, { lt := hj, row := ?_, bound := hpj }, rfl⟩
        rw [hrow', ite_eq_right (hold j hj sj hsj hpj)]; exact hsj
    · rintro ⟨j, sj, hbj, rfl⟩
      have hj := hbj.lt
      have hsj := hbj.row
      have hpj := hbj.bound
      rw [hrow'] at hsj
      by_cases e : j = F
      · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj; exact Or.inl hp1
      · rw [ite_eq_right e] at hsj
        exact Or.inr ((hs.ports _).2 ⟨j, sj, { lt := hj, row := hsj, bound := hpj }, rfl⟩)
  case nodup => exact List.nodup_cons.2 ⟨hnotin, hs.nodup⟩
  case apart =>
    intro i j si sj hi hj hsi hsj hpi hpj hij
    show ¬ (portOfSock si).Overlaps (portOfSock sj)
    rw [hrow'] at hsi hsj
    by_cases ei : i = F
    · rw [ite_eq_left ei, Result.ok.injEq, Option.some.injEq] at hsi
      subst hsi
      have ej : j ≠ F := fun e => hij (by rw [ei, e])
      rw [ite_eq_right ej] at hsj
      intro ho
      rw [hp1] at ho
      exact hnc j hj ⟨sj, hsj, hpj, overlaps_symm ho⟩
    · rw [ite_eq_right ei] at hsi
      by_cases ej : j = F
      · rw [ite_eq_left ej, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj
        exact fun ho => hnc i hi ⟨si, hsi, hpi, by rw [hp1] at ho; exact ho⟩
      · rw [ite_eq_right ej] at hsj
        exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
  case heldPorts => exact fun h hh' => List.mem_cons_of_mem _ (hs.heldPorts h hh')
  case rows => exact Exists.intro g nextRows
  case far =>
    intro i hi
    have e : i ≠ F := fun e => by rw [e] at hi; omega
    rw [hupj i e]
    exact hs.far i hi
  case boot =>
    rw [show ({ s with rows := back (some s1), ephemeral_binds := eb' } : Udp X M P R AD).rows =
      back (some s1) from rfl]
    refine { mode := hs.boot.mode, ports := fun p' => ?_, acquiring := fun j sj hj hsj hb => ?_ }
    · show p' ∈ q.host.bootstrap ↔ _
      rw [hs.boot.ports p']
      constructor
      · rintro ⟨j, sj, hbat', rfl⟩
        have hj := hbat'.lt
        have hsj := hbat'.row
        have hpj := hbat'.bound
        have hb := hbat'.acquiring
        have hc := hbat'.boot
        refine ⟨j, sj, { lt := hj, row := ?_, bound := hpj, acquiring := hb, boot := hc }, rfl⟩
        rw [hrow', ite_eq_right (hold j hj sj hsj hpj)]; exact hsj
      · rintro ⟨j, sj, hbat, rfl⟩
        have hj := hbat.lt
        have hsj := hbat.row
        have hpj := hbat.bound
        have hb := hbat.acquiring
        have hc := hbat.boot
        rw [hrow'] at hsj
        by_cases e : j = F
        · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
          subst hsj; rw [h1b] at hb; cases hb
        · rw [ite_eq_right e] at hsj; exact ⟨j, sj, { lt := hj, row := hsj, bound := hpj, acquiring := hb, boot := hc }, rfl⟩
    · rw [hrow'] at hsj
      by_cases e : j = F
      · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj; rw [h1b] at hb; cases hb
      · rw [ite_eq_right e] at hsj; exact hs.boot.acquiring j sj hj hsj hb

/-- Ephemeral bind (`req.port = 0`, RFC 6056 Algorithm 1) after address and
remote-port checks have passed. -/
private theorem bind_ephemeral_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n)
    {g : Nat → List (Udp.Host.SendRequest × Option Udp.Host.Address)}
    (rowView : RowsWithSends mem c s q ups n g)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8)
    (hp0 : req.port = 0#u16)
    (hloc : ∀ a, (bindOf req).address = some a → a ∈ hostAddressesOf c)
    (hrem : ∀ ra rp, (bindOf req).remote = some (ra, rp) →
      1 ≤ rp ∧ rp < 65536 ∧ ∀ la, (bindOf req).address = some la → la.sameFamily ra = true) :
    let d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
    ∃ x s', Returns (Udp.bind_ephemeral mem s req) (x, s')
      (∃ r host', HostAnswer mem c q.host
        (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) host'
        (some x, out) s'
        { q with host := host',
                 ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                   (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
        ups n ∧ BindQueues mem c s s'
          { q with host := host',
                   ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                     (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
          (ups ++ [.answer (some x, out)]) n g) := by
  dsimp only
  set d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req) with hddef
  have hR : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows i; exact ⟨o, hrowAt.row⟩
  obtain ⟨fo, hflo, hflm⟩ := find_free_row_loop_spec (X := X) mem s.rows n hR
    n.val 0#usize (by simp) (by simp)
  have hffr : Udp.find_free_row mem s = ok fo := by
    unfold Udp.find_free_row; simp [hs.count, hflo]
  have hreq0 : (bindOf req).port = 0 := by simp [bindOf, hp0]
  have hh : ({ q.host with ports := q.host.ports } : Udp.Host.State) = q.host := rfl
  rcases fo with _ | F
  · have hle := no_free_row_slotCount_le hs (fun j hj => hflm j (by simp) hj)
    refine ⟨.Bound (.Refused .TableFull) none, s,
        { returns := by unfold Udp.bind_ephemeral; simp [hffr],
          after := ⟨.refused .tableFull, q.host,
                  { step := ⟨⟨c.slotCount, rfl, hle⟩, hh.symm⟩,
                    answer := rfl,
                    sim := ?_ }, Or.inl rfl⟩ }⟩
    exact sim_ups hs (fun j => by rw [handlePort_append])
  · obtain ⟨-, hFn, hfree⟩ := hflm
    obtain ⟨s0, hs0, hs0p⟩ := hfree
    obtain ⟨rand, hrand⟩ : ∃ r, ephemeral_draw s.ephemeral_key s.ephemeral_binds = ok r :=
      ⟨_, ephemeral_draw_eq _ _⟩
    have hrand_c : ephemeral_draw c.ephemeralKey s.ephemeral_binds = ok rand := by
      rw [← hs.ephemeral.1]; exact hrand
    have hd_eq : d = { rand := rand.val } :=
      ephemeralDrawOf_eq c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
        s.ephemeral_binds rand hs.ephemeral.2 hrand_c
    set eb1 : U64 := core.num.U64.wrapping_add s.ephemeral_binds 1#u64 with heb1
    have heb1_val : eb1.val = (q.ephemeralBinds + 1) % 2 ^ 64 := by
      have hwrap : eb1.val = (s.ephemeral_binds.val + 1) % 2 ^ 64 := by
        rw [heb1, core.num.U64.wrapping_add_val_eq]
        have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by scalar_tac
        rw [hsz]
        rfl
      rw [hwrap, hs.ephemeral.2, Nat.mod_add_mod]
    obtain ⟨g0, hg0, hgn0, hperm0⟩ := hs.rows
    have hs_eb : Sim mem c ({ s with ephemeral_binds := eb1 } : Udp X M P R AD)
        { q with ephemeralBinds := q.ephemeralBinds + 1 } ups n :=
      (by
        refine sim_frame hs [.ephemeralBinds] [.ephemeralBinds] (by sim_same) (by sim_kept) ?_
        sim_rest
        case ephemeral => exact ⟨hs.ephemeral.1, heb1_val⟩)
    obtain ⟨po, hsel, heph, hpo⟩ := select_ephemeral_spec (X := X) mem hs_eb hR req rand
    have hreq_eq : ({ (bindOf req) with port := 0 } : Udp.Host.BindRequest) = bindOf req := by
      rcases req with ⟨addr, port, rem⟩
      simp only [bindOf] at *
      rw [hp0]; rfl
    rw [hreq_eq, ← hd_eq] at heph
    rcases po with _ | port
    · refine ⟨.Bound (.Refused .NoEphemeralPort) none, { s with ephemeral_binds := eb1 },
        { returns := by unfold Udp.bind_ephemeral; simp [hffr, hrand, lift, ← heb1, hsel],
          after := ⟨.refused .noEphemeralPort, q.host,
                { step := ⟨⟨hreq0, heph⟩, hh.symm⟩,
                  answer := rfl,
                  sim := ?_ }, Or.inl rfl⟩ }⟩
      simpa [Udp.Host.nextEphemeralBinds, hreq0] using
        sim_ups hs_eb (fun j => by rw [handlePort_append])
    · obtain ⟨hge, hpne0, hnc⟩ := hpo port rfl
      obtain ⟨o', back, hrowAt⟩ := hRows.law.agree s.rows F
      have hro' := hrowAt.row
      have hrm := hrowAt.row_mut
      rw [hs0, Result.ok.injEq] at hro'; subst hro'
      have hsb := socket_bind_bound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 { req with port := port } hpne0
      obtain ⟨s2, hck, hcs2⟩ := check_source_row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM
        { s0 with
          port := port
          address := req.address
          checked4 := SourceCheck.Unchecked
          checked6 := SourceCheck.Unchecked
          remote := req.remote
          bootstrap := Bootstrap.Off } (hg0 F s0 hFn hs0).tx mem.AddressListInst s.addresses hs.config.addresses s.source4 s.source6 hs.config.source4 hs.config.source6
      have h2p := hcs2.port
      have h2a := hcs2.address
      have h2r := hcs2.remote
      have h2rx := hcs2.rx
      have h2b := hcs2.bootstrap
      have h2tx := hcs2.tx
      obtain ⟨hnotin, hsim', sends⟩ := sim_bind_free mem hRows hs rowView { req with port := port } out
        hpne0 hFn hs0 hs0p hrm hnc eb1 (q.ephemeralBinds + 1) heb1_val s2 h2p h2a h2r h2rx h2b hcs2.wait_v6 hcs2.tx_len
        (fun g' htx => by
          obtain ⟨s3, hck3, hcs3⟩ := check_source_row (c := c) mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM
            { s0 with
              port := port
              address := req.address
              checked4 := SourceCheck.Unchecked
              checked6 := SourceCheck.Unchecked
              remote := req.remote
              bootstrap := Bootstrap.Off } htx mem.AddressListInst s.addresses hs.config.addresses s.source4 s.source6 hs.config.source4 hs.config.source6
          have h3tx := hcs3.tx
          rw [hck, Result.ok.injEq] at hck3
          subst hck3
          exact h3tx)
      set chosen := ({ req with port := port } : fictionet_interface_datagrams_with_ports.BindRequest)
      have hbe : Udp.bind_ephemeral mem s req =
          ok (.Bound (.Bound (UdpBuild.receivePort port (address := req.address) (remote := req.remote))) (some F),
            { s with rows := back (some s2), ephemeral_binds := eb1 }) := by
        unfold Udp.bind_ephemeral
        dsimp only [chosen] at hsb
        simp [hffr, hrand, lift, ← heb1, hsel, hrm, hsb, hck]
      refine ⟨_, _,
          { returns := hbe,
            after := ⟨.bound (bindOf chosen).receivePort,
              { q.host with ports := (bindOf chosen).receivePort :: q.host.ports },
                    { step := ⟨UdpClause.bound_iff.mpr { address_held := hloc, remote_ok := hrem, fresh := hnotin, port := Or.inr { zero := hreq0, selected := ⟨port.val, rfl, heph⟩ } }, rfl⟩,
                      answer := rfl,
                      sim := ?_ }, ?_⟩ }⟩
      · simpa [Udp.Host.nextEphemeralBinds, hreq0, chosen] using hsim'
      · simpa [Udp.Host.nextEphemeralBinds, hreq0, chosen] using sends

/-- Any bind call (`admits := True`) is `rfc/udp`'s bind rule (`Step` on
`.bind`): refused for remote port zero (RFC 8085 5.1), for a local address not
belonging to the host (RFC 1122 4.1.5), for a family mismatch between local and
remote addresses, when every socket row is already bound (`TableFull`), when an
ephemeral bind finds no suitable port (`NoEphemeralPort`), or when an explicit
port overlaps an existing receive port (`InUse`); otherwise the receive port
created (ephemeral via RFC 6056 Algorithm 1 when `req.port = 0`, or explicit),
keeping `Sim`. -/
theorem bind_sim_from_rows
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n) (now : U64)
    {g : Nat → List (Udp.Host.SendRequest × Option Udp.Host.Address)}
    (rowView : RowsWithSends mem c s q ups n g)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    let d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
    ∃ x s', Returns (Udp.call mem s now (.Bind req) out) (x, s', out)
      (∃ r host', HostAnswer mem c q.host
        (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) host'
        (x, out) s'
        { q with host := host',
                 ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                   (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
        ups n ∧ BindQueues mem c s s'
          { q with host := host',
                   ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                     (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
          (ups ++ [.answer (x, out)]) n g) := by
  dsimp only
  set d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req) with hddef
  have hcall : ∀ x s', Udp.bind mem s req =
      ok (x, s') → Udp.call mem s now
        (.Bind req) out = ok (some x, s', out) := by
    intro x s' h; simp [Udp.call, h]
  have hh : ({ q.host with ports := q.host.ports } : Udp.Host.State) = q.host := rfl
  -- Shared finish for an explicit nonzero port once the scan loop returns `(bo, oh, rt)`.
  have finish : ∀ (h0 : req.port ≠ 0#u16)
      (bo : fictionet_interface_datagrams_with_ports.BindOutcome) (oh : Option Usize) (rt : R),
      Udp.bind mem s req =
        ok (.Bound bo oh, { s with rows := rt }) →
      (∀ a, (bindOf req).address = some a → a ∈ hostAddressesOf c) →
      (∀ ra rp, (bindOf req).remote = some (ra, rp) →
        1 ≤ rp ∧ rp < 65536 ∧ ∀ la, (bindOf req).address = some la → la.sameFamily ra = true) →
      LoopOut mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.fictionet_corelayerRowsSelf_RowsSocketInst
        (fun s1 => Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst s1 s.source4 s.source6
          s.addresses)
        s.rows req 0#usize n (bo, oh, rt) →
      ∃ x s', Returns (Udp.call mem s now (.Bind req) out) (x, s', out)
        (∃ r host', HostAnswer mem c q.host
          (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) host'
          (x, out) s'
          { q with host := host',
                   ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                     (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
          ups n ∧ BindQueues mem c s s'
          { q with host := host',
                   ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                     (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
          (ups ++ [.answer (x, out)]) n g) := by
    intro h0 bo oh rt hbind hloc hrem hm
    have hreq_ne0 : (bindOf req).port ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
    cases hm with
    | clash j hcl =>
      have hj := hcl.below
      obtain ⟨sj, hsj, hpj, hoj⟩ := hcl.clash
      have hEq := hcl.refused
      cases hEq
      refine ⟨some (.Bound (.Refused .InUse) none), _,
          { returns := hcall _ _ hbind,
            after := ⟨.refused .inUse, q.host,
              { step := ⟨⟨portOfSock sj, (hs.ports _).2 ⟨j, sj, { lt := hj, row := hsj, bound := hpj }, rfl⟩, hoj⟩, hh.symm⟩,
                answer := rfl,
                sim := ?_ }, Or.inl rfl⟩ }⟩
      exact sim_ups hs (fun hd => by rw [handlePort_append])
    | full hnc hnofree hEq =>
      cases hEq
      have hle := no_free_row_slotCount_le hs hnofree
      refine ⟨some (.Bound (.Refused .TableFull) none), _,
          { returns := hcall _ _ hbind,
            after := ⟨.refused .tableFull, q.host, { step := ⟨⟨c.slotCount, rfl, hle⟩, hh.symm⟩, answer := rfl, sim := ?_ }, Or.inl rfl⟩ }⟩
      exact sim_ups hs (fun hd => by rw [handlePort_append])
    | binds hnc F w hlb =>
      have hrm0 := hlb.row
      have hb0 := hlb.bind
      have hck0 := hlb.check
      have hEq0 := hlb.result
      generalize w.sock = s0 at hrm0 hb0
      generalize w.back = back at hrm0 hEq0
      generalize w.outcome = o at hb0 hEq0
      generalize w.bound = s1 at hb0 hck0
      generalize w.checked = s2 at hck0 hEq0
      have hFn : F.val < n.val := hlb.below
      have hrm : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows F = ok (some s0, back) := hrm0
      have hb : Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 req = ok (o, s1) := hb0
      have hck : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst s1 s.source4 s.source6 s.addresses = ok s2 :=
        hck0
      have hEq : (bo, oh, rt) = (o, some F, back (some s2)) := hEq0
      cases hEq
      rw [socket_bind_bound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 req h0, Result.ok.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨s0', hs0, hp0⟩ := hlb.free
      obtain ⟨o', back', hrowAt⟩ := hRows.law.agree s.rows F
      have hro := hrowAt.row
      have hrm' := hrowAt.row_mut
      rw [hrm, Result.ok.injEq, Prod.mk.injEq] at hrm'
      obtain ⟨rfl, -⟩ := hrm'
      rw [hs0, Result.ok.injEq, Option.some.injEq] at hro; subst s0'
      have hrow0 := (hs.rows.choose_spec.1 F s0 hFn hs0).tx
      obtain ⟨s3, hck3, hcs3⟩ := check_source_row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM
        { s0 with
          port := req.port
          address := req.address
          checked4 := SourceCheck.Unchecked
          checked6 := SourceCheck.Unchecked
          remote := req.remote
          bootstrap := Bootstrap.Off } hrow0 mem.AddressListInst s.addresses hs.config.addresses s.source4 s.source6 hs.config.source4 hs.config.source6
      have h3p := hcs3.port
      have h3a := hcs3.address
      have h3r := hcs3.remote
      have h3rx := hcs3.rx
      have h3b := hcs3.bootstrap
      rw [hck, Result.ok.injEq] at hck3
      subst hck3
      obtain ⟨hnotin, hsim', sends⟩ := sim_bind_free mem hRows hs rowView req out h0 hFn hs0 hp0 hrm
        (fun j hj => hnc j (by simp) hj) s.ephemeral_binds q.ephemeralBinds hs.ephemeral.2 s2 h3p h3a h3r
        h3rx h3b hcs3.wait_v6 hcs3.tx_len (fun g' htx => by
          obtain ⟨s4, hck4, hcs4⟩ := check_source_row (c := c) mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM
            { s0 with
              port := req.port
              address := req.address
              checked4 := SourceCheck.Unchecked
              checked6 := SourceCheck.Unchecked
              remote := req.remote
              bootstrap := Bootstrap.Off } htx mem.AddressListInst s.addresses hs.config.addresses s.source4 s.source6 hs.config.source4 hs.config.source6
          have h4tx := hcs4.tx
          rw [hck, Result.ok.injEq] at hck4
          subst hck4
          exact h4tx)
      refine ⟨_, _,
          { returns := hcall _ _ hbind,
            after := ⟨.bound (bindOf req).receivePort,
              { q.host with ports := (bindOf req).receivePort :: q.host.ports },
                    { step := ⟨UdpClause.bound_iff.mpr { address_held := hloc, remote_ok := hrem, fresh := hnotin, port := Or.inl ⟨rfl, (by simp [bindOf, Udp.Host.BindRequest.receivePort]; scalar_tac)⟩ }, rfl⟩,
                      answer := rfl,
                      sim := ?_ }, ?_⟩ }⟩
      · simpa [Udp.Host.nextEphemeralBinds, hreq_ne0] using hsim'
      · simpa [Udp.Host.nextEphemeralBinds, hreq_ne0] using sends
  have hchkAll : ∀ (rq : fictionet_interface_datagrams_with_ports.BindRequest), rq.port ≠ 0#u16 →
      ∀ F s0, F.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows F = ok (some s0) → s0.port = 0#u16 →
      ∀ o s1, Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 rq = ok (o, s1) →
        ∃ s2, Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
          mem.AddressListInst s1 s.source4 s.source6 s.addresses = ok s2 := by
    intro rq hrq F s0 hF hs0 _ o s1 hb
    rw [socket_bind_bound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 rq hrq, Result.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    obtain ⟨s2, hck, -⟩ := check_source_row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM
      { s0 with
        port := rq.port
        address := rq.address
        checked4 := SourceCheck.Unchecked
        checked6 := SourceCheck.Unchecked
        remote := rq.remote
        bootstrap := Bootstrap.Off } (hs.rows.choose_spec.1 F s0 hF hs0).tx mem.AddressListInst s.addresses hs.config.addresses s.source4 s.source6 hs.config.source4 hs.config.source6
    exact ⟨s2, hck⟩
  rcases req with ⟨addr, port, rem⟩
  cases rem with
  | none =>
    cases addr with
    | none =>
      by_cases h0 : port = 0#u16
      · subst h0
        obtain ⟨x, s', he⟩ :=
          bind_ephemeral_sim mem hM hRows hs rowView (UdpBuild.bindRequest 0#u16) out rfl
            (fun a h => by simp [bindOf] at h) (fun _ _ h => by simp [bindOf, remoteOf] at h)
        exact ⟨some x, s',
            { returns := hcall _ _ (by unfold Udp.bind; simp [he.returns]),
              after := he.after }⟩
      · obtain ⟨⟨bo, oh, rt⟩, hres⟩ := bind_loop_generic mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows s.rows
          (UdpBuild.bindRequest port) n hs.count
          (fun s1 => Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst s1 s.source4 s.source6
            s.addresses)
          (fun free at' => Udp.bind_loop0 mem
            s.rows s.source4 s.source6 s.addresses port n free at')
          (fun free at' => by rw [Udp.bind_loop0]; rfl)
          (hchkAll _ h0)
          n.val 0#usize core.num.Usize.MAX (by simp) (by simp)
          (.none rfl (fun j hj => by simp at hj))
        exact finish h0 bo oh rt (by unfold Udp.bind; simp [h0, hs.count, hres.returns])
          (fun a h => by simp [bindOf] at h)
          (fun _ _ h => by simp [bindOf, remoteOf] at h) hres.after
    | some a =>
      obtain ⟨bown, hown, hownv⟩ := own_spec (X := X) mem hcfg
        hs.config.source4 hs.config.source6 hs.config.addresses a
      cases bown
      · refine ⟨some (.Bound (.Refused .NotLocal) none), s,
          { returns := hcall _ _ (by unfold Udp.bind; simp [hown]),
            after := ⟨.refused .notLocal, q.host,
                  { step := ⟨⟨toAddress a, by simp [bindOf], fun h => by
                      have := hownv.2 h; cases this⟩, hh.symm⟩,
                    answer := rfl,
                    sim := sim_ups hs (fun hd => by rw [handlePort_append]) }, Or.inl rfl⟩ }⟩
      · have haloc : toAddress a ∈ hostAddressesOf c := hownv.1 rfl
        by_cases h0 : port = 0#u16
        · subst h0
          obtain ⟨x, s', he⟩ :=
            bind_ephemeral_sim mem hM hRows hs rowView (UdpBuild.bindRequest 0#u16 (address := some a)) out rfl
              (fun a' h => by simp [bindOf] at h; subst h; exact haloc)
              (fun _ _ h => by simp [bindOf, remoteOf] at h)
          exact ⟨some x, s',
              { returns := hcall _ _ (by unfold Udp.bind; simp [hown, he.returns]),
                after := he.after }⟩
        · obtain ⟨⟨bo, oh, rt⟩, hres⟩ := bind_loop_generic mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows s.rows
            (UdpBuild.bindRequest port (address := some a)) n hs.count
            (fun s1 => Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst s1 s.source4 s.source6
              s.addresses)
            (fun free at' => Udp.bind_loop1 mem
              s.rows s.source4 s.source6 s.addresses a port n free at')
            (fun free at' => by rw [Udp.bind_loop1]; rfl)
            (hchkAll _ h0)
            n.val 0#usize core.num.Usize.MAX (by simp) (by simp)
            (.none rfl (fun j hj => by simp at hj))
          exact finish h0 bo oh rt (by unfold Udp.bind; simp [hown, h0, hs.count, hres.returns])
            (fun a' h => by simp [bindOf] at h; subst h; exact haloc)
            (fun _ _ h => by simp [bindOf, remoteOf] at h) hres.after
  | some p =>
    rcases p with ⟨ra, rp⟩
    by_cases hrp0 : rp = 0#u16
    · subst hrp0
      refine ⟨some (.Bound (.Refused .PortZero) none), s,
          { returns := hcall _ _ (by unfold Udp.bind; rfl),
            after := ⟨.refused .portZero, q.host,
                    { step := ⟨Or.inr ⟨toAddress ra, by simp [bindOf, remoteOf]⟩, hh.symm⟩,
                      answer := rfl,
                      sim := sim_ups hs (fun hd => by rw [handlePort_append]) }, Or.inl rfl⟩ }⟩
    · have hrp_pos : 1 ≤ rp.val := by
        have : rp.val ≠ 0 := fun h => hrp0 (UScalar.eq_of_val_eq h)
        omega
      cases addr with
      | none =>
        by_cases h0 : port = 0#u16
        · subst h0
          obtain ⟨x, s', he⟩ :=
            bind_ephemeral_sim mem hM hRows hs rowView (UdpBuild.bindRequest 0#u16 (remote := some (ra, rp))) out rfl
              (fun a h => by simp [bindOf] at h) (fun ra' rp' hrem => by
                simp only [bindOf, remoteOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrem
                obtain ⟨rfl, rfl⟩ := hrem
                exact ⟨hrp_pos, by scalar_tac, fun la hla => by simp [bindOf] at hla⟩)
          exact ⟨some x, s',
              { returns := hcall _ _ (by
                  rw [udp_bind_some_ne_zero _ s none 0#u16 ra rp hrp0]; simp [he.returns]),
                after := he.after }⟩
        · obtain ⟨⟨bo, oh, rt⟩, hres⟩ := bind_loop_generic mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows s.rows
            (UdpBuild.bindRequest port (remote := some (ra, rp))) n hs.count
            (fun s1 => Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst s1 s.source4 s.source6
              s.addresses)
            (fun free at' => Udp.bind_loop2 mem
              s.rows s.source4 s.source6 s.addresses port ra rp n free at')
            (fun free at' => by rw [Udp.bind_loop2]; rfl)
            (hchkAll _ h0)
            n.val 0#usize core.num.Usize.MAX (by simp) (by simp)
            (.none rfl (fun j hj => by simp at hj))
          refine finish h0 bo oh rt (by
              rw [udp_bind_some_ne_zero _ s none port ra rp hrp0]
              simp only [h0, ↓reduceIte, hs.count, bind_ok, hres.returns]; rfl)
            (fun a h => by simp [bindOf] at h) (fun ra' rp' hrem => ?_) hres.after
          simp only [bindOf, remoteOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrem
          obtain ⟨rfl, rfl⟩ := hrem
          exact ⟨hrp_pos, by scalar_tac, fun la hla => by simp [bindOf] at hla⟩
      | some a =>
        obtain ⟨bown, hown, hownv⟩ := own_spec (X := X) mem hcfg
          hs.config.source4 hs.config.source6 hs.config.addresses a
        cases bown
        · refine ⟨some (.Bound (.Refused .NotLocal) none), s,
            { returns := hcall _ _ (by
                rw [udp_bind_some_ne_zero _ s (some a) port ra rp hrp0]
                simp only [hown, bind_ok, Bool.false_eq_true, ↓reduceIte]),
              after := ⟨.refused .notLocal, q.host,
                    { step := ⟨⟨toAddress a, by simp [bindOf], fun h => by
                        have := hownv.2 h; cases this⟩, hh.symm⟩,
                      answer := rfl,
                      sim := sim_ups hs (fun hd => by rw [handlePort_append]) }, Or.inl rfl⟩ }⟩
        · have haloc : toAddress a ∈ hostAddressesOf c := hownv.1 rfl
          have hsf := same_family_spec a ra
          cases hsfv : (toAddress a).sameFamily (toAddress ra)
          · rw [hsfv] at hsf
            refine ⟨some (.Bound (.Refused .FamilyMismatch) none), s,
                { returns := hcall _ _ (by
                    rw [udp_bind_some_ne_zero _ s (some a) port ra rp hrp0]
                    simp only [hown, hsf, bind_ok, Bool.false_eq_true, ↓reduceIte]),
                  after := ⟨.refused .familyMismatch, q.host,
                          { step := ⟨UdpClause.bind_familyMismatch_iff.mpr ⟨toAddress a, toAddress ra, rp.val,
                                { address := by simp [bindOf], remote := by simp [bindOf, remoteOf],
                                  differ := hsfv }⟩,
                              hh.symm⟩,
                            answer := rfl,
                            sim := sim_ups hs (fun hd => by rw [handlePort_append]) }, Or.inl rfl⟩ }⟩
          · rw [hsfv] at hsf
            by_cases h0 : port = 0#u16
            · subst h0
              obtain ⟨x, s', he⟩ :=
                bind_ephemeral_sim mem hM hRows hs rowView (UdpBuild.bindRequest 0#u16 (address := some a) (remote := some (ra, rp))) out rfl
                  (fun a' h => by simp [bindOf] at h; subst h; exact haloc) (fun ra' rp' hrem => by
                    simp only [bindOf, remoteOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrem
                    obtain ⟨rfl, rfl⟩ := hrem
                    exact ⟨hrp_pos, by scalar_tac, fun la hla => by simp [bindOf] at hla; subst hla; exact hsfv⟩)
              exact ⟨some x, s',
                  { returns := hcall _ _ (by
                      rw [udp_bind_some_ne_zero _ s (some a) 0#u16 ra rp hrp0]
                      simp [hown, hsf, he.returns]),
                    after := he.after }⟩
            · obtain ⟨⟨bo, oh, rt⟩, hres⟩ := bind_loop_generic mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows s.rows
                (UdpBuild.bindRequest port (address := some a) (remote := some (ra, rp))) n hs.count
                (fun s1 => Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst s1 s.source4 s.source6
                  s.addresses)
                (fun free at' => Udp.bind_loop3 mem
                  s.rows s.source4 s.source6 s.addresses a port ra rp n free at')
                (fun free at' => by rw [Udp.bind_loop3]; rfl)
                (hchkAll _ h0)
                n.val 0#usize core.num.Usize.MAX (by simp) (by simp)
                (.none rfl (fun j hj => by simp at hj))
              refine finish h0 bo oh rt (by
                  rw [udp_bind_some_ne_zero _ s (some a) port ra rp hrp0]
                  simp only [hown, hsf, h0, ↓reduceIte, hs.count, bind_ok, hres.returns]; rfl)
                (fun a' h => by simp [bindOf] at h; subst h; exact haloc) (fun ra' rp' hrem => ?_) hres.after
              simp only [bindOf, remoteOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrem
              obtain ⟨rfl, rfl⟩ := hrem
              exact ⟨hrp_pos, by scalar_tac, fun la hla => by simp [bindOf] at hla; subst hla; exact hsfv⟩

theorem bind_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n) (now : U64)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    let d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
    ∃ x s', Returns (Udp.call mem s now (.Bind req) out) (x, s', out)
      (∃ r host', HostAnswer mem c q.host
        (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) host'
        (x, out) s'
        { q with host := host',
                 ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                   (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
        ups n) := by
  obtain ⟨g, view⟩ := hs.rows
  obtain ⟨x, next, result⟩ := bind_sim_from_rows mem hM hRows hcfg hs now view req out
  obtain ⟨r, host, effect, _⟩ := result.after
  exact ⟨x, next, result.returns, r, host, effect⟩

end UdpLayerSim
