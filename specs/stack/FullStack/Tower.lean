module
public import FullStack.Pair
@[expose] public section

/-! The tower: `Ip`, the TCP/IP seam, `TcpHost` and `Http1Host`, stacked
with identity joins. The three composed theorems and `tower_starts`, over
the named inputs of `Contracts.lean`.

Stage 1 is `tcp_on_ip_refines` and stage 2 is `http1_on_tcp_on_ip_refines`
with `tower_starts`. Each is counted only when its inputs are supplied by the
lanes' theorems for the four real machines. Until then these are theorems
about any four machines that meet the contracts. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace FullStack

open Machines

variable {C₁ C₂ C₃ C₄ S₁ S₂ S₃ S₄ A₁ A₂ A₃ A₄ B D X₁ Y₁ X₂ Y₂ X₃ Y₃ U W : Type}

section Machines

variable (ip : Machine C₁ S₁ A₁ B X₁ Y₁ D) (seam : Machine C₂ S₂ A₂ X₁ X₂ Y₂ Y₁)
  (tcp : Machine C₃ S₃ A₃ X₂ X₃ Y₃ Y₂) (http : Machine C₄ S₄ A₄ X₃ U W Y₃)
  (b₁ : Boundary ip seam) (b₂ : Boundary (ip.stack seam b₁) tcp)
  (b₃ : Boundary ((ip.stack seam b₁).stack tcp b₂) http)

/-- The seam on IP. -/
noncomputable abbrev ipSeam := ip.stack seam b₁

/-- The TCP host on the seam on IP. -/
noncomputable abbrev tcpOnIp := (ip.stack seam b₁).stack tcp b₂

/-- The HTTP/1 host on the TCP host on the seam on IP. -/
noncomputable abbrev http1OnTcpOnIp := ((ip.stack seam b₁).stack tcp b₂).stack http b₃

end Machines

variable {ip : Machine C₁ S₁ A₁ B X₁ Y₁ D} {seam : Machine C₂ S₂ A₂ X₁ X₂ Y₂ Y₁}
  {tcp : Machine C₃ S₃ A₃ X₂ X₃ Y₃ Y₂} {http : Machine C₄ S₄ A₄ X₃ U W Y₃}
  {b₁ : Boundary ip seam} {b₂ : Boundary (ip.stack seam b₁) tcp}
  {b₃ : Boundary ((ip.stack seam b₁).stack tcp b₂) http}

/-! ## Stage 1: TCP on IP -/

/-- The translated stack of `Ip` and the seam refines the pair's spec. -/
theorem ip_seam_refines (hip : ip.Proved) (hseam : seam.Proved) (hb₁ : b₁.Proved)
    {cfg : C₁ × C₂} (valid : (ipSeam ip seam b₁).Valid cfg) :
    Refines (ip.layer.stack seam.layer (same X₁ Y₁)) (Spec.stack (b₁.joint cfg.1 cfg.2))
      (stackR ip.R seam.R) :=
  (hip.stack hseam hb₁).refines cfg valid

/-- The translated stack of `Ip`, the seam and the TCP host refines the spec
of the three: `stack_refines` again, with the pair as the lower machine. -/
theorem tcp_on_ip_refines (hip : ip.Proved) (hseam : seam.Proved) (htcp : tcp.Proved)
    (hb₁ : b₁.Proved) (hb₂ : b₂.Proved)
    {cfg : (C₁ × C₂) × C₃} (valid : (tcpOnIp ip seam tcp b₁ b₂).Valid cfg) :
    Refines ((ip.layer.stack seam.layer (same X₁ Y₁)).stack tcp.layer (same X₂ Y₂))
      (Spec.stack (b₂.joint cfg.1 cfg.2)) (stackR (stackR ip.R seam.R) tcp.R) :=
  ((hip.stack hseam hb₁).stack htcp hb₂).refines cfg valid

/-- The three start in the spec of the three: `stack_starts` twice. The
stack is refused only when one of its machines is. -/
theorem tcp_on_ip_starts (hip : Starts ip.new ip.spec ip.R ip.Valid)
    (hseam : Starts seam.new seam.spec seam.R seam.Valid)
    (htcp : Starts tcp.new tcp.spec tcp.R tcp.Valid) :
    Starts (stackNew (stackNew ip.new seam.new ()) tcp.new ())
      (fun cfg : (C₁ × C₂) × C₃ => Spec.stack (b₂.joint cfg.1 cfg.2))
      (stackR (stackR ip.R seam.R (Ad := Same X₁ Y₁)) tcp.R (Ad := Same X₂ Y₂))
      (fun cfg => (ip.Valid cfg.1.1 ∧ seam.Valid cfg.1.2) ∧ tcp.Valid cfg.2) :=
  Machine.stack_starts (b := b₂) (Machine.stack_starts (b := b₁) hip hseam) htcp

/-! ## UDP on IP

The seam has two faces over one state, and each face is a `Machine` of its
own. The UDP tower is `Ip`, the seam's UDP face and `Udp`. It is the same
composition as stage 1 with other inputs: the UDP face's contract (X2), the
UDP engine's (U4), and the two boundaries' (C1, A3). -/

section Udp

variable {Cu₂ Cu₃ Su₂ Su₃ Au₂ Au₃ Xu Yu Uu Wu : Type}
  {seamUdp : Machine Cu₂ Su₂ Au₂ X₁ Xu Yu Y₁} {udp : Machine Cu₃ Su₃ Au₃ Xu Uu Wu Yu}
  {u₁ : Boundary ip seamUdp} {u₂ : Boundary (ip.stack seamUdp u₁) udp}

/-- The translated stack of `Ip`, the seam's UDP face and `Udp` refines the
spec of the three. -/
theorem udp_on_ip_refines (hip : ip.Proved) (hseam : seamUdp.Proved) (hudp : udp.Proved)
    (hu₁ : u₁.Proved) (hu₂ : u₂.Proved)
    {cfg : (C₁ × Cu₂) × Cu₃} (valid : (tcpOnIp ip seamUdp udp u₁ u₂).Valid cfg) :
    Refines ((ip.layer.stack seamUdp.layer (same X₁ Y₁)).stack udp.layer (same Xu Yu))
      (Spec.stack (u₂.joint cfg.1 cfg.2)) (stackR (stackR ip.R seamUdp.R) udp.R) :=
  tcp_on_ip_refines hip hseam hudp hu₁ hu₂ valid

/-- The UDP tower starts in the spec of the three. -/
theorem udp_on_ip_starts (hip : Starts ip.new ip.spec ip.R ip.Valid)
    (hseam : Starts seamUdp.new seamUdp.spec seamUdp.R seamUdp.Valid)
    (hudp : Starts udp.new udp.spec udp.R udp.Valid) :
    Starts (stackNew (stackNew ip.new seamUdp.new ()) udp.new ())
      (fun cfg : (C₁ × Cu₂) × Cu₃ => Spec.stack (u₂.joint cfg.1 cfg.2))
      (stackR (stackR ip.R seamUdp.R (Ad := Same X₁ Y₁)) udp.R (Ad := Same Xu Yu))
      (fun cfg => (ip.Valid cfg.1.1 ∧ seamUdp.Valid cfg.1.2) ∧ udp.Valid cfg.2) :=
  tcp_on_ip_starts hip hseam hudp

end Udp

/-! ## Stage 2: HTTP/1.1 on TCP on IP -/

/-- The translated stack of all four machines refines the spec of the four. -/
theorem http1_on_tcp_on_ip_refines (hip : ip.Proved) (hseam : seam.Proved)
    (htcp : tcp.Proved) (hhttp : http.Proved)
    (hb₁ : b₁.Proved) (hb₂ : b₂.Proved) (hb₃ : b₃.Proved)
    {cfg : ((C₁ × C₂) × C₃) × C₄} (valid : (http1OnTcpOnIp ip seam tcp http b₁ b₂ b₃).Valid cfg) :
    Refines
      (((ip.layer.stack seam.layer (same X₁ Y₁)).stack tcp.layer (same X₂ Y₂)).stack http.layer
        (same X₃ Y₃))
      (Spec.stack (b₃.joint cfg.1 cfg.2))
      (stackR (stackR (stackR ip.R seam.R) tcp.R) http.R) :=
  (((hip.stack hseam hb₁).stack htcp hb₂).stack hhttp hb₃).refines cfg valid

/-! ## One configuration

The tower is built from one configuration. `split` computes the four
machines' configurations from it, so two machines that must agree (the
seam's view of IP and IP itself) are built from the same data, and no
hypothesis relates them. -/

section One

variable {Cfg : Type}

variable (ip seam tcp http) in
/-- A tower configuration is valid when each of the four machines' is. -/
def Tower.Valid (split : Cfg → ((C₁ × C₂) × C₃) × C₄) (cfg : Cfg) : Prop :=
  ip.Valid (split cfg).1.1.1 ∧ seam.Valid (split cfg).1.1.2 ∧ tcp.Valid (split cfg).1.2 ∧
    http.Valid (split cfg).2

variable (b₁ b₂ b₃) in
/-- The configurations `split` computes agree at each of the three joins. -/
def Tower.Agrees (split : Cfg → ((C₁ × C₂) × C₃) × C₄) : Prop :=
  ∀ cfg, Tower.Valid ip seam tcp http split cfg →
    b₁.Agree (split cfg).1.1.1 (split cfg).1.1.2 ∧ b₂.Agree (split cfg).1.1 (split cfg).1.2 ∧
      b₃.Agree (split cfg).1 (split cfg).2

variable (ip seam tcp http b₁ b₂ b₃) in
/-- The tower as one machine with one configuration. -/
noncomputable def tower (split : Cfg → ((C₁ × C₂) × C₃) × C₄) :
    Machine Cfg
      (stack.Stack (stack.Stack (stack.Stack S₁ S₂ (Same X₁ Y₁)) S₃ (Same X₂ Y₂)) S₄ (Same X₃ Y₃))
      (((A₁ × A₂) × A₃) × A₄) B U W D :=
  ((http1OnTcpOnIp ip seam tcp http b₁ b₂ b₃).comap split).narrow
    (Tower.Valid ip seam tcp http split)

/-- The tower meets the contract its four machines meet. -/
theorem tower_proved (hip : ip.Proved) (hseam : seam.Proved) (htcp : tcp.Proved)
    (hhttp : http.Proved) (hb₁ : b₁.Proved) (hb₂ : b₂.Proved) (hb₃ : b₃.Proved)
    {split : Cfg → ((C₁ × C₂) × C₃) × C₄} (agree : Tower.Agrees b₁ b₂ b₃ split) :
    (tower ip seam tcp http b₁ b₂ b₃ split).Proved :=
  ((((hip.stack hseam hb₁).stack htcp hb₂).stack hhttp hb₃).comap split).narrow fun cfg v => by
    obtain ⟨g₁, g₂, g₃⟩ := agree cfg v
    exact ⟨⟨⟨v.1, v.2.1, g₁⟩, v.2.2.1, g₂⟩, v.2.2.2, g₃⟩

/-- The tower's constructor returns for every configuration, refuses only
one that is invalid for one of the four machines, and otherwise builds a
tower related to an initial state of the tower's spec: `stack_starts` three
times. It needs only the four machines' `Starts`. -/
theorem tower_starts (hip : Starts ip.new ip.spec ip.R ip.Valid)
    (hseam : Starts seam.new seam.spec seam.R seam.Valid)
    (htcp : Starts tcp.new tcp.spec tcp.R tcp.Valid)
    (hhttp : Starts http.new http.spec http.R http.Valid)
    (split : Cfg → ((C₁ × C₂) × C₃) × C₄) :
    Starts
      (fun cfg => stackNew (stackNew (stackNew ip.new seam.new ()) tcp.new ()) http.new ()
        (split cfg))
      (fun cfg => Spec.stack (b₃.joint (split cfg).1 (split cfg).2))
      (stackR (stackR (stackR ip.R seam.R (Ad := Same X₁ Y₁)) tcp.R (Ad := Same X₂ Y₂)) http.R
        (Ad := Same X₃ Y₃))
      (Tower.Valid ip seam tcp http split) :=
  starts_narrow
    (starts_comap
      (Machine.stack_starts (b := b₃)
        (Machine.stack_starts (b := b₂) (Machine.stack_starts (b := b₁) hip hseam) htcp) hhttp)
      split)
    (fun _ v => ⟨⟨⟨v.1, v.2.1⟩, v.2.2.1⟩, v.2.2.2⟩)

/-- The translated tower refines the spec of the four, for every valid
configuration. This is `http1_on_tcp_on_ip_refines` at the configurations
`split` computes. -/
theorem tower_refines (hip : ip.Proved) (hseam : seam.Proved) (htcp : tcp.Proved)
    (hhttp : http.Proved) (hb₁ : b₁.Proved) (hb₂ : b₂.Proved) (hb₃ : b₃.Proved)
    {split : Cfg → ((C₁ × C₂) × C₃) × C₄} (agree : Tower.Agrees b₁ b₂ b₃ split)
    {cfg : Cfg} (valid : Tower.Valid ip seam tcp http split cfg) :
    Refines
      (((ip.layer.stack seam.layer (same X₁ Y₁)).stack tcp.layer (same X₂ Y₂)).stack http.layer
        (same X₃ Y₃))
      (Spec.stack (b₃.joint (split cfg).1 (split cfg).2))
      (stackR (stackR (stackR ip.R seam.R) tcp.R) http.R) :=
  (tower_proved hip hseam htcp hhttp hb₁ hb₂ hb₃ agree).refines cfg valid

end One

/-! ## What the tower's invariant says -/

/-- The invariant of the tower's spec, taken apart. Each machine's own
invariant holds, and at each of the three joins the upper machine has taken
from below exactly what the lower gave up, and the lower has taken from
above exactly what the upper gave down. -/
theorem tower_inv {c : ((C₁ × C₂) × C₃) × C₄} {a : ((A₁ × A₂) × A₃) × A₄}
    (h : (Spec.stack (b₃.joint c.1 c.2)).Inv a) :
    (ip.spec c.1.1.1).Inv a.1.1.1 ∧ (seam.spec c.1.1.2).Inv a.1.1.2 ∧
      (tcp.spec c.1.2).Inv a.1.2 ∧ (http.spec c.2).Inv a.2 ∧
      ((seam.spec c.1.1.2).trace a.1.1.2).below = ((ip.spec c.1.1.1).trace a.1.1.1).up ∧
      ((ip.spec c.1.1.1).trace a.1.1.1).above = ((seam.spec c.1.1.2).trace a.1.1.2).down ∧
      ((tcp.spec c.1.2).trace a.1.2).below = ((seam.spec c.1.1.2).trace a.1.1.2).up ∧
      ((seam.spec c.1.1.2).trace a.1.1.2).above = ((tcp.spec c.1.2).trace a.1.2).down ∧
      ((http.spec c.2).trace a.2).below = ((tcp.spec c.1.2).trace a.1.2).up ∧
      ((tcp.spec c.1.2).trace a.1.2).above = ((http.spec c.2).trace a.2).down := by
  obtain ⟨⟨⟨i₁, i₂, e₁, e₂, -, -⟩, i₃, e₃, e₄, -, -⟩, i₄, e₅, e₆, -, -⟩ := h
  exact ⟨i₁, i₂, i₃, i₄, e₁.trans (List.map_id _), e₂.trans (List.map_id _),
    e₃.trans (List.map_id _), e₄.trans (List.map_id _), e₅.trans (List.map_id _),
    e₆.trans (List.map_id _)⟩

/-- The tower, run by any world. A valid configuration builds a tower.
Whatever a world then does to it (steps from below and from above on any
sources, pulls and skips of its outputs, in any order), every translated
call returns into a state related to a state of the four specs in which all
of `tower_inv` holds. -/
theorem tower_reach {Cfg : Type} (hip : ip.Proved) (hseam : seam.Proved) (htcp : tcp.Proved)
    (hhttp : http.Proved) (hb₁ : b₁.Proved) (hb₂ : b₂.Proved) (hb₃ : b₃.Proved)
    {split : Cfg → ((C₁ × C₂) × C₃) × C₄} (agree : Tower.Agrees b₁ b₂ b₃ split)
    {cfg : Cfg} (valid : Tower.Valid ip seam tcp http split cfg) :
    ∃ s a, (tower ip seam tcp http b₁ b₂ b₃ split).new cfg = ok (some s) ∧
      (Spec.stack (b₃.joint (split cfg).1 (split cfg).2)).init a ∧
      stackR (stackR (stackR ip.R seam.R) tcp.R) http.R s a ∧
      ∀ s', Reach (tower ip seam tcp http b₁ b₂ b₃ split).layer s s' →
        ∃ a', stackR (stackR (stackR ip.R seam.R) tcp.R) http.R s' a' ∧
          (Spec.stack (b₃.joint (split cfg).1 (split cfg).2)).Inv a' :=
  (tower_proved hip hseam htcp hhttp hb₁ hb₂ hb₃ agree).reach valid

#print axioms ip_seam_refines
#print axioms tcp_on_ip_refines
#print axioms tcp_on_ip_starts
#print axioms udp_on_ip_refines
#print axioms udp_on_ip_starts
#print axioms http1_on_tcp_on_ip_refines
#print axioms tower_starts
#print axioms tower_refines
#print axioms tower_inv
#print axioms tower_reach

end FullStack
