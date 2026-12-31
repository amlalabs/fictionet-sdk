import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Sim.Answer

/-! # Effect of `Udp::bind`

`BindRun`: every run of `bind`: its refusals, a bind to port zero handed to
`bind_ephemeral`, and a bind to any other port, which scans the rows for a
clash and a free one (`LoopOut`). The only proofs that unfold `bind` and its
loops. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc
open fictionet_interface_datagrams_with_ports (BindRequest BindOutcome FromUdp)

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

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
  clash : Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst t req j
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
  free : Free mem t F
  /-- No row before `F` is free. -/
  first : ∀ j : Usize, j.val < F.val → ¬ Free mem t j
  /-- `row_mut` hands `F`'s socket and its write-back. -/
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t F = ok (some w.sock, w.back)
  /-- `Socket.bind` binds the socket. -/
  bind : Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
     mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst w.sock req = ok (w.outcome, w.bound)
  /-- The source check passes. -/
  check : chk w.bound = ok w.checked
  /-- The loop returns the outcome, `F`, and the checked socket written back. -/
  result : r = (w.outcome, some F, w.back (some w.checked))

/-- Where the bind loop's scan stands on free rows before `at'`: none found
yet (`free` is `usize::MAX`), or `free` is the first free row. -/
inductive FreeSoFar (t : R) (free at' : Usize) : Prop
  /-- No row before `at'` is free. -/
  | none (max : free = core.num.Usize.MAX) (below : ∀ j : Usize, j.val < at'.val → ¬ Free mem t j)
  /-- `free`, before `at'`, is the first free row. -/
  | first (lt : free.val < at'.val) (is_free : Free mem t free)
      (before : ∀ j : Usize, j.val < free.val → ¬ Free mem t j)

/-- What the bind loop returns, scanning from `at'`: a clash at some `j`; or,
with no clash from `at'` on, `TableFull` when no row is free, or `req` bound
into the first free row `F` through `w`. -/
inductive LoopOut
    (chk : Socket M P → Result (Socket M P)) (t : R)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (at' count : Usize)
    (r : fictionet_interface_datagrams_with_ports.BindOutcome × Option Usize × R) : Prop
  /-- The socket at `j` clashes, and the loop refuses with `InUse`. -/
  | clash (j : Usize) (h : LoopClash mem t req at' count j r)
  /-- No clash and no free row: the loop refuses with `TableFull`. -/
  | full (no_clash : ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst t req j)
      (no_free : ∀ j : Usize, j.val < count.val → ¬ Free mem t j)
      (refused : r = (.Refused .TableFull, none, t))
  /-- No clash: `req` is bound into the first free row `F`. -/
  | binds (no_clash : ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst t req j)
      (F : Usize) (w : @BindTrace M P R) (h : LoopBinds mem chk t req count F w r)

/-- `loop` is a scan of the first `count` rows for `req`, from the free row found so far and the row it stands at. The
four loops of `bind` are such scans. -/
def BindScan (t : R) (req : fictionet_interface_datagrams_with_ports.BindRequest) (count : Usize)
    (chk : Socket M P → Result (Socket M P))
    (loop : Usize → Usize →
      Result (fictionet_interface_datagrams_with_ports.BindOutcome × Option Usize × R)) : Prop :=
  ∀ free at', loop free at' = do
    if at' < count then
      let o ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at'
      match o with
      | none =>
        let at1 ← at' + 1#usize
        loop free at1
      | some s =>
        if s.port = 0#u16 then
          let free1 ←
            if free = core.num.Usize.MAX then do
              let b ← Socket.unbound mem.coreconvertAsRefSelf_MetaSliceMetaInst
                mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
                mem.coreconvertAsMutSelf_PayloadSliceU8Inst s
              if b then ok at' else ok free
            else ok free
          let at1 ← at' + 1#usize
          loop free1 at1
        else
          let rp ← Socket.receive_port mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
             mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s
          let b ← overlaps rp req
          if b then
            ok (.Refused .InUse, none, t)
          else
            let at1 ← at' + 1#usize
            loop free at1
    else
      let (o, back) ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t free
      match o with
      | none => ok (.Refused .TableFull, none, back none)
      | some s =>
        let (outcome, s1) ← Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
           mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s req
        let s2 ← chk s1
        ok (outcome, some free, back (some s2))

/-- Shared specification for `bind_loop0`, `bind_loop1`, `bind_loop2`, and
`bind_loop3`: the loop refuses at the first bound socket that overlaps `req`; with
none, it binds the first free socket, or refuses with `TableFull` when every
socket row is already bound. -/
theorem bind_loop_generic
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (t : R) (req : fictionet_interface_datagrams_with_ports.BindRequest) (count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t = ok count)
    (chk : Socket M P → Result (Socket M P))
    (loop : Usize → Usize →
      Result (fictionet_interface_datagrams_with_ports.BindOutcome × Option Usize × R))
    (hunfold : BindScan mem t req count chk loop)
    (answers : UnboundAnswers mem t)
    (hchk : ∀ F s0, F.val < count.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t F = ok (some s0) → s0.port = 0#u16 →
      ∀ o s1, Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
         mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0 req = ok (o, s1) →
        ∃ s2, chk s1 = ok s2) :
    ∀ (k : Nat) (at' free : Usize), count.val - at'.val = k → at'.val ≤ count.val →
      FreeSoFar mem t free at' →
      ∃ r, Returns (loop free at') r (LoopOut mem chk t req at' count r) := by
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
      obtain ⟨ob, s1, hb⟩ := socket_bind_ok mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
         mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s req
      obtain ⟨s2, hck⟩ := hchk free s (by omega) hs hp0.port ob s1 hb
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
    have step : ∀ (free1 : Usize) (nf : ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst t req at') (inv : FreeSoFar mem t free1 at1),
        ∃ r, Returns (loop free1 at1) r (LoopOut mem chk t req at' count r) := by
      intro free1 nf inv
      obtain ⟨r, hres⟩ := ih at1 free1 (by omega) (by omega) inv
      have ext : (∀ j : Usize, at1.val ≤ j.val → j.val < count.val → ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst t req j) →
          ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst t req j := by
        intro hnc j hj hj' hc
        by_cases e : j.val = at'.val
        · have : j = at' := UScalar.eq_of_val_eq e
          subst this
          exact nf hc
        · exact hnc j (by omega) hj' hc
      refine ⟨r, { hres with after := ?_ }⟩
      cases hres.after with
      | clash j hc => exact .clash j { hc with scanned := by have := hc.scanned; omega }
      | full hnc hnf heq => exact .full (ext hnc) hnf heq
      | binds hnc F w hb => exact .binds (ext hnc) F w hb
    have skip : ¬ Free mem t at' → FreeSoFar mem t free at1 := by
      intro nfr
      cases hfree with
      | none hmax hnone =>
        refine .none hmax (fun j hj => ?_)
        by_cases e : j.val = at'.val
        · have : j = at' := UScalar.eq_of_val_eq e
          subst this; exact nfr
        · exact hnone j (by omega)
      | first hl hF hfirst =>
        exact .first (by omega) hF hfirst
    rcases o with _ | s
    · have nf : ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst t req at' := fun ⟨s, hs, _⟩ => by rw [hro] at hs; simp at hs
      have nfr : ¬ Free mem t at' := fun ⟨s, hs, _⟩ => by rw [hro] at hs; simp at hs
      obtain ⟨r, hres⟩ := step free nf (skip nfr)
      refine ⟨r, { hres with returns := ?_ }⟩
      rw [hunfold]
      simp only [hlt, ↓reduceIte, hro, bind_ok, hat1, hres.returns]
    · by_cases hp0 : s.port = 0#u16
      · have nf : ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst t req at' := fun ⟨s', hs, hp, _⟩ => by
          rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs; exact hp hp0
        obtain ⟨b, hb⟩ := answers hro
        by_cases hmx : free = core.num.Usize.MAX
        · cases b
          · obtain ⟨r, hres⟩ := step free nf (skip fun ⟨s', hs, hp⟩ => by
              obtain rfl := Option.some.inj (Library.ok_inj (hro.symm.trans hs))
              cases Library.ok_inj (hb.symm.trans hp))
            refine ⟨r, { hres with returns := ?_ }⟩
            rw [hunfold]
            simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hmx, hb, Bool.false_eq_true, hat1]
            exact hmx ▸ hres.returns
          · have inv : FreeSoFar mem t at' at1 := by
              refine .first (by omega) ⟨s, hro, hb⟩ (fun j hj => ?_)
              cases hfree with
              | none _ hnone =>
                exact hnone j hj
              | first hl _ _ =>
                have := max_val; rw [hmx] at hl; scalar_tac
            obtain ⟨r, hres⟩ := step at' nf inv
            refine ⟨r, { hres with returns := ?_ }⟩
            rw [hunfold]
            simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hmx, hb, hat1, hres.returns]
        · have inv : FreeSoFar mem t free at1 := by
            cases hfree with
            | none hmax _ =>
              exact absurd hmax hmx
            | first hl hF hfirst =>
              exact .first (by omega) hF hfirst
          obtain ⟨r, hres⟩ := step free nf inv
          refine ⟨r, { hres with returns := ?_ }⟩
          rw [hunfold]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hmx, hat1, hres.returns]
      · obtain ⟨b, hb, hbv⟩ := overlaps_spec (UdpBuild.receivePort s.port (address := s.address) (remote := s.remote)) req
        have hrp : Socket.receive_port mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
           mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s = ok (UdpBuild.receivePort s.port (address := s.address) (remote := s.remote)) :=
          UdpEffect.socket_receive_port_eq mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
             mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s
        have nfr : ¬ Free mem t at' := fun ⟨s', hs, hp⟩ => by
          rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs; exact hp0 hp.port
        cases b
        · have nf : ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst t req at' := fun ⟨s', hs, _, ho⟩ => by
            rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs
            exact absurd (hbv.2 ho) (by simp)
          obtain ⟨r, hres⟩ := step free nf (skip nfr)
          refine ⟨r, { hres with returns := ?_ }⟩
          rw [hunfold]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hrp, hb, hat1, hres.returns, Bool.false_eq_true]
        · refine ⟨_, { returns := ?_,
                       after := LoopOut.clash at'
                         { scanned := le_refl _, below := hltv, clash := ⟨s, hro, hp0, hbv.1 rfl⟩, refused := rfl } }⟩
          rw [hunfold]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hrp, hb]

/-- What a bind has to meet before a port is looked for: the local address is
the host's, the remote port is not zero, and the two addresses are of one
family. -/
structure BindAdmitted (s : Udp X M P R AD) (req : BindRequest) : Prop where
  /-- The host holds the local address. -/
  held : ∀ a, req.address = some a → Udp.own mem s a = ok true
  /-- The remote port is not zero. -/
  remote : ∀ ra rp, req.remote = some (ra, rp) → rp ≠ 0#u16
  /-- The addresses are of one family. -/
  family : ∀ a ra rp, req.address = some a → req.remote = some (ra, rp) →
    (toAddress a).sameFamily (toAddress ra) = true

/-- The source check a bind runs on the socket it wrote. -/
abbrev bindCheck (s : Udp X M P R AD) (bound : Socket M P) : Result (Socket M P) :=
  Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
    mem.AddressListInst bound s.source4 s.source6 s.addresses

section Scans

variable (s : Udp X M P R AD) (n : Usize) (port : U16) (a ra : fictionet_core.addresses.Address) (rp : U16)

theorem bind_loop0_scan : BindScan mem s.rows ⟨none, port, none⟩ n (bindCheck mem s)
    (Udp.bind_loop0 mem s.rows s.source4 s.source6 s.addresses port n) := fun _ _ => by rw [Udp.bind_loop0]; rfl

theorem bind_loop1_scan : BindScan mem s.rows ⟨some a, port, none⟩ n (bindCheck mem s)
    (Udp.bind_loop1 mem s.rows s.source4 s.source6 s.addresses a port n) := fun _ _ => by rw [Udp.bind_loop1]; rfl

theorem bind_loop2_scan : BindScan mem s.rows ⟨none, port, some (ra, rp)⟩ n (bindCheck mem s)
    (Udp.bind_loop2 mem s.rows s.source4 s.source6 s.addresses port ra rp n) := fun _ _ => by rw [Udp.bind_loop2]; rfl

theorem bind_loop3_scan : BindScan mem s.rows ⟨some a, port, some (ra, rp)⟩ n (bindCheck mem s)
    (Udp.bind_loop3 mem s.rows s.source4 s.source6 s.addresses a port ra rp n) :=
  fun _ _ => by rw [Udp.bind_loop3]; rfl

end Scans

/-- The runs of `bind` on `n` rows. -/
inductive BindRun (s : Udp X M P R AD) (req : BindRequest) (n : Usize) :
    Result (FromUdp Usize Usize fictionet_interface_datagrams.IcmpMessage × Udp X M P R AD) → Prop
  /-- The remote port is zero. -/
  | port_zero (ra : fictionet_core.addresses.Address) (remote : req.remote = some (ra, 0#u16)) :
      BindRun s req n (ok (.Bound (.Refused .PortZero) none, s))
  /-- The host does not hold the local address. -/
  | not_local (a : fictionet_core.addresses.Address) (address : req.address = some a)
      (other : Udp.own mem s a = ok false) :
      BindRun s req n (ok (.Bound (.Refused .NotLocal) none, s))
  /-- The local and remote addresses are of two families. -/
  | mismatch (a ra : fictionet_core.addresses.Address) (rp : U16) (address : req.address = some a)
      (remote : req.remote = some (ra, rp))
      (differ : (toAddress a).sameFamily (toAddress ra) = false) :
      BindRun s req n (ok (.Bound (.Refused .FamilyMismatch) none, s))
  /-- Port zero asks for an ephemeral port. -/
  | ephemeral (admitted : BindAdmitted mem s req) (zero : req.port = 0#u16) :
      BindRun s req n (Udp.bind_ephemeral mem s req)
  /-- Any other port is bound, or refused, by the scan of the rows. -/
  | explicit (admitted : BindAdmitted mem s req) (some_ : req.port ≠ 0#u16)
      {outcome : BindOutcome} {handle : Option Usize} {rows : R}
      (scan : LoopOut mem (bindCheck mem s) s.rows req 0#usize n
        (outcome, handle, rows)) :
      BindRun s req n (ok (.Bound outcome handle, { s with rows := rows }))

/-- `bind` with a remote port other than zero, by the local address. -/
theorem udp_bind_some_ne_zero
    (s : Udp X M P R AD)
    (addr : Option fictionet_core.addresses.Address) (port : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (hrp0 : rp ≠ 0#u16) :
    Udp.bind mem s (UdpBuild.bindRequest port (address := addr) (remote := some (ra, rp))) =
      (match addr with
      | none =>
        if port = 0#u16 then Udp.bind_ephemeral mem s (UdpBuild.bindRequest port (remote := some (ra, rp)))
        else do
          let count ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows
          let (bo, o, t) ← Udp.bind_loop2 mem s.rows s.source4 s.source6 s.addresses port ra rp count
            core.num.Usize.MAX 0#usize
          ok (.Bound bo o, { s with rows := t })
      | some a => do
        let b ← Udp.own mem s a
        if b then
          let b1 ← same_family a ra
          if b1 then
            if port = 0#u16 then Udp.bind_ephemeral mem s (UdpBuild.bindRequest port (address := some a) (remote := some (ra, rp)))
            else do
              let count ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows
              let (bo, o, t) ← Udp.bind_loop3 mem s.rows s.source4 s.source6 s.addresses a port ra rp
                count core.num.Usize.MAX 0#usize
              ok (.Bound bo o, { s with rows := t })
          else
            ok (.Bound (.Refused .FamilyMismatch) none, s)
        else
          ok (.Bound (.Refused .NotLocal) none, s)) := by
  rcases rp with ⟨⟨⟨n, hn⟩⟩⟩
  cases n with
  | zero =>
    exfalso; exact hrp0 (UScalar.eq_of_val_eq rfl)
  | succ k =>
    cases addr <;> (unfold Udp.bind; rfl)

/-- Every run of `bind`, when the source check of a free socket it binds
answers. -/
theorem bind_spec (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (s : Udp X M P R AD) (req : BindRequest) {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (answers : UnboundAnswers mem s.rows)
    (owns : ∀ a, req.address = some a → ∃ b, Udp.own mem s a = ok b)
    (checks : ∀ F s0, F.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows F = ok (some s0) → s0.port = 0#u16 →
      ∀ o s1, Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        s0 req = ok (o, s1) → ∃ s2, bindCheck mem s s1 = ok s2) :
    BindRun mem s req n (Udp.bind mem s req) := by
  have scan := fun loop unfolds => bind_loop_generic mem laws s.rows req n count (bindCheck mem s)
    loop unfolds answers checks n.val 0#usize core.num.Usize.MAX (by simp) (by simp)
    (.none rfl (fun j hj => by simp at hj))
  rcases req with ⟨addr, port, rem⟩
  cases rem with
  | none =>
    cases addr with
    | none =>
      have admitted : BindAdmitted mem s ⟨none, port, none⟩ :=
        { held := nofun, remote := nofun, family := nofun }
      by_cases zero : port = 0#u16
      · have run : Udp.bind mem s ⟨none, port, none⟩ = Udp.bind_ephemeral mem s ⟨none, port, none⟩ := by
          unfold Udp.bind; simp only [zero, ↓reduceIte]
        rw [run]; exact .ephemeral admitted zero
      · obtain ⟨⟨bo, oh, rt⟩, out⟩ := scan _ (bind_loop0_scan mem s n port)
        have run : Udp.bind mem s ⟨none, port, none⟩ = ok (.Bound bo oh, { s with rows := rt }) := by
          unfold Udp.bind; simp only [zero, ↓reduceIte, count, bind_ok, out.returns]; rfl
        rw [run]; exact .explicit admitted zero out.after
    | some a =>
      obtain ⟨b, own⟩ := owns a rfl
      cases b with
      | false =>
        have run : Udp.bind mem s ⟨some a, port, none⟩ = ok (.Bound (.Refused .NotLocal) none, s) := by
          unfold Udp.bind; simp only [own, bind_ok, Bool.false_eq_true, ↓reduceIte]
        rw [run]; exact .not_local a rfl own
      | true =>
        have admitted : BindAdmitted mem s ⟨some a, port, none⟩ :=
          { held := fun _ e => Option.some.inj e ▸ own, remote := nofun, family := nofun }
        by_cases zero : port = 0#u16
        · have run : Udp.bind mem s ⟨some a, port, none⟩ = Udp.bind_ephemeral mem s ⟨some a, port, none⟩ := by
            unfold Udp.bind; simp only [own, bind_ok, zero, ↓reduceIte]
          rw [run]; exact .ephemeral admitted zero
        · obtain ⟨⟨bo, oh, rt⟩, out⟩ := scan _ (bind_loop1_scan mem s n port a)
          have run : Udp.bind mem s ⟨some a, port, none⟩ = ok (.Bound bo oh, { s with rows := rt }) := by
            unfold Udp.bind; simp only [own, zero, ↓reduceIte, count, bind_ok, out.returns]; rfl
          rw [run]; exact .explicit admitted zero out.after
  | some p =>
    rcases p with ⟨ra, rp⟩
    by_cases some_ : rp = 0#u16
    · subst some_
      have run : Udp.bind mem s ⟨addr, port, some (ra, 0#u16)⟩ = ok (.Bound (.Refused .PortZero) none, s) := by
        unfold Udp.bind; rfl
      rw [run]; exact .port_zero ra rfl
    · have reads := fun addr => udp_bind_some_ne_zero mem s addr port ra rp some_
      cases addr with
      | none =>
        have admitted : BindAdmitted mem s ⟨none, port, some (ra, rp)⟩ :=
          { held := nofun, remote := fun _ _ e => by cases e; exact some_, family := nofun }
        by_cases zero : port = 0#u16
        · have run : Udp.bind mem s ⟨none, port, some (ra, rp)⟩ =
              Udp.bind_ephemeral mem s ⟨none, port, some (ra, rp)⟩ := by
            refine (reads none).trans ?_; simp only [zero, ↓reduceIte]
          rw [run]; exact .ephemeral admitted zero
        · obtain ⟨⟨bo, oh, rt⟩, out⟩ := scan _ (bind_loop2_scan mem s n port ra rp)
          have run : Udp.bind mem s ⟨none, port, some (ra, rp)⟩ = ok (.Bound bo oh, { s with rows := rt }) := by
            refine (reads none).trans ?_; simp only [zero, ↓reduceIte, count, bind_ok, out.returns]; rfl
          rw [run]; exact .explicit admitted zero out.after
      | some a =>
        obtain ⟨b, own⟩ := owns a rfl
        cases b with
        | false =>
          have run : Udp.bind mem s ⟨some a, port, some (ra, rp)⟩ = ok (.Bound (.Refused .NotLocal) none, s) := by
            refine (reads (some a)).trans ?_; simp only [own, bind_ok, Bool.false_eq_true, ↓reduceIte]
          rw [run]; exact .not_local a rfl own
        | true =>
          have family := UdpEffect.same_family_spec a ra
          cases same_ : (toAddress a).sameFamily (toAddress ra) with
          | false =>
            rw [same_] at family
            have run : Udp.bind mem s ⟨some a, port, some (ra, rp)⟩ =
                ok (.Bound (.Refused .FamilyMismatch) none, s) := by
              refine (reads (some a)).trans ?_; simp only [own, family, bind_ok, Bool.false_eq_true, ↓reduceIte]
            rw [run]; exact .mismatch a ra rp rfl rfl same_
          | true =>
            rw [same_] at family
            have admitted : BindAdmitted mem s ⟨some a, port, some (ra, rp)⟩ :=
              { held := fun _ e => Option.some.inj e ▸ own
                remote := fun _ _ e => by cases e; exact some_
                family := fun _ _ _ e e' => by cases e; cases e'; exact same_ }
            by_cases zero : port = 0#u16
            · have run : Udp.bind mem s ⟨some a, port, some (ra, rp)⟩ =
                  Udp.bind_ephemeral mem s ⟨some a, port, some (ra, rp)⟩ := by
                refine (reads (some a)).trans ?_; simp only [own, family, bind_ok, zero, ↓reduceIte]
              rw [run]; exact .ephemeral admitted zero
            · obtain ⟨⟨bo, oh, rt⟩, out⟩ := scan _ (bind_loop3_scan mem s n port a ra rp)
              have run : Udp.bind mem s ⟨some a, port, some (ra, rp)⟩ =
                  ok (.Bound bo oh, { s with rows := rt }) := by
                refine (reads (some a)).trans ?_
                simp only [own, family, zero, ↓reduceIte, count, bind_ok, out.returns]; rfl
              rw [run]; exact .explicit admitted zero out.after

end UdpLayerSim
