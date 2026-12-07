module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.LocalProperties.InjectiveDimension
public import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
public import Mathlib.RingTheory.Regular.ProjectiveDimension
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Topology.Sheaves.Flasque

@[expose] public section

namespace Mathoverflow112786

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open IsLocalRing Opposite TopologicalSpace Topology
open scoped Pointwise

universe u

noncomputable section

open TopCat.Presheaf Category ShortComplex Opens OpenNhds
open PrimeSpectrum Scheme.Modules Function

def IsRegularScheme (X : Scheme) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

def HasFiniteKrullDim (X : Scheme) : Prop :=
  topologicalKrullDim X ≠ ⊤

theorem regularLocal_isDomain (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R := by
  sorry

theorem regularLocal_injectiveDimension_le (R : Type u) [CommRing R] [IsRegularLocalRing R]
    {d : ℕ} (hdim : ringKrullDim R ≤ (d : ℕ)) (N : ModuleCat.{u} R) :
    injectiveDimension N ≤ (d : ℕ) := by
  sorry

theorem regularLocal_projectiveDimension_le (R : Type u) [CommRing R] [IsRegularLocalRing R]
    {d : ℕ} (hdim : ringKrullDim R ≤ (d : ℕ)) (M : ModuleCat.{u} R) :
    projectiveDimension M ≤ (d : ℕ) := by
  sorry

theorem regularLocal_residueField_projectiveDimension_eq (R : Type u) [CommRing R]
    [IsRegularLocalRing R] {d : ℕ} (hdim : ringKrullDim R = (d : ℕ)) :
    projectiveDimension (ModuleCat.of R (ResidueField R)) = (d : ℕ) := by
  sorry

theorem regularLocal_residueField_injectiveDimension_eq (R : Type u) [CommRing R]
    [IsRegularLocalRing R] {d : ℕ} (hdim : ringKrullDim R = (d : ℕ)) :
    injectiveDimension (ModuleCat.of R (ResidueField R)) = (d : ℕ) := by
  sorry

theorem isRegularLocalRing_iff_residueField_homological (R : Type u) [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] :
    (IsRegularLocalRing R ↔
      projectiveDimension (ModuleCat.of R (ResidueField R)) ≠ ⊤) ∧
    (IsRegularLocalRing R ↔
      injectiveDimension (ModuleCat.of R (ResidueField R)) ≠ ⊤) := by
  sorry

theorem regularLocal_isRegularRing (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsRegularRing R := by
  sorry

theorem regularRing_injectiveDimension_le (A : Type u) [CommRing A] [IsRegularRing A]
    {d : ℕ} (hdim : ringKrullDim A ≤ (d : ℕ)) (N : ModuleCat.{u} A) :
    injectiveDimension N ≤ (d : ℕ) := by
  sorry

theorem regularRing_projectiveDimension_le (A : Type u) [CommRing A] [IsRegularRing A]
    {d : ℕ} (hdim : ringKrullDim A ≤ (d : ℕ)) (M : ModuleCat.{u} A) :
    projectiveDimension M ≤ (d : ℕ) := by
  sorry

theorem grothendieck_sheafCohomology_vanishing (X : TopCat.{u}) [NoetherianSpace X] {d : ℕ}
    (hdim : topologicalKrullDim X ≤ (d : ℕ))
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (∀ q : ℕ, d < q → Subsingleton (Sheaf.H.{u} F q)) ∧
    (∀ U : Opens X, ∃ ρ : Sheaf.H.{u} F d →+ Sheaf.H.{u} (U.sheafRestrict.obj F) d,
      Function.Surjective ρ) := by
  sorry

def HasFlasqueResolutionLE {X : TopCat.{u}} : TopCat.Sheaf AddCommGrpCat.{u} X → ℕ → Prop
  | F, 0 => F.IsFlasque
  | F, n + 1 =>
    ∃ S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X),
      S.ShortExact ∧ Nonempty (S.X₁ ≅ F) ∧ S.X₂.IsFlasque ∧ HasFlasqueResolutionLE S.X₃ n

theorem grothendieck_flasque_resolution (X : TopCat.{u}) [NoetherianSpace X] {d : ℕ}
    (hdim : topologicalKrullDim X ≤ (d : ℕ)) (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    HasFlasqueResolutionLE F d := by
  sorry

noncomputable def skyscraperModule (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) : X.Modules where
  val :=
    { obj := fun V ↦
        letI : ∀ _ : PLift (x ∈ V.unop), Module (X.ringCatSheaf.obj.obj V) N :=
          fun h ↦ Module.compHom N (X.presheaf.germ V.unop x h.down).hom
        ModuleCat.of (X.ringCatSheaf.obj.obj V) (PLift (x ∈ V.unop) → N)
      map := fun {V W} i ↦
        letI : ∀ _ : PLift (x ∈ V.unop), Module (X.ringCatSheaf.obj.obj V) N :=
          fun h ↦ Module.compHom N (X.presheaf.germ V.unop x h.down).hom
        letI : ∀ _ : PLift (x ∈ W.unop), Module (X.ringCatSheaf.obj.obj W) N :=
          fun h ↦ Module.compHom N (X.presheaf.germ W.unop x h.down).hom
        letI : Module (X.ringCatSheaf.obj.obj V) (PLift (x ∈ W.unop) → N) :=
          Module.compHom (PLift (x ∈ W.unop) → N) (X.ringCatSheaf.obj.map i).hom
        ModuleCat.ofHom
          { toFun := fun (s : PLift (x ∈ V.unop) → N) (hW : PLift (x ∈ W.unop)) ↦
              s ⟨i.unop.le hW.down⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun r s ↦ funext fun hW ↦
              congrArg (fun t : X.presheaf.stalk x ↦ t • s ⟨i.unop.le hW.down⟩)
                (TopCat.Presheaf.germ_res_apply X.presheaf i.unop x hW.down r).symm }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  isSheaf :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun _ W sf hsf ↦
      Classical.byCases
        (fun h : ∃ a, x ∈ W a ↦
          ⟨fun _ ↦ sf h.choose ⟨h.choose_spec⟩,
           fun a ↦ funext fun ha ↦
             (congrFun (hsf a h.choose)
               ⟨show x ∈ W a ⊓ W h.choose from ⟨ha.down, h.choose_spec⟩⟩).symm,
           fun _ hg ↦ funext fun _ ↦ congrFun (hg h.choose) ⟨h.choose_spec⟩⟩)
        (fun h ↦
          ⟨0,
           fun a ↦ funext fun ha ↦ False.elim (h ⟨a, ha.down⟩),
           fun _ _ ↦ funext fun hx ↦
             False.elim (h (TopologicalSpace.Opens.mem_iSup.mp hx.down))⟩)

noncomputable instance schemeModuleStalkModule (X : Scheme.{u}) (M : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  letI (i : (OpenNhds x)ᵒᵖ) :
      Module (((OpenNhds.inclusion x).op ⋙ X.ringCatSheaf.obj).obj i)
        (((OpenNhds.inclusion x).op ⋙ M.presheaf).obj i) :=
    inferInstanceAs (Module (X.ringCatSheaf.obj.obj (op i.unop.1)) (M.val.obj (op i.unop.1)))
  Limits.IsColimit.module ((OpenNhds.inclusion x).op ⋙ X.ringCatSheaf.obj)
    ((OpenNhds.inclusion x).op ⋙ M.presheaf)
    (fun _ _ _ ↦ M.val.map_smul _ _ _)
    (Limits.isColimitOfPreserves (forget₂ CommRingCat.{u} RingCat.{u})
      (Limits.colimit.isColimit ((OpenNhds.inclusion x).op ⋙ X.presheaf)))
    (Limits.colimit.isColimit ((OpenNhds.inclusion x).op ⋙ M.presheaf))

theorem skyscraperModule_injectiveDimension_eq (X : Scheme.{u}) (x : X)
    (N : ModuleCat.{u} (X.presheaf.stalk x)) :
    injectiveDimension (skyscraperModule X x N) = injectiveDimension N := by
  sorry

theorem injectiveDimension_le_two_mul_krullDim (X : Scheme.{u}) [IsNoetherian X]
    (hreg : IsRegularScheme X) {d : ℕ} (hdim : topologicalKrullDim X ≤ (d : ℕ))
    (M : X.Modules) :
    injectiveDimension M ≤ ((2 * d : ℕ) : WithBot ℕ∞) := by
  sorry

theorem globalInjectiveDimension_bounds (X : Scheme.{u}) [IsNoetherian X]
    (hreg : IsRegularScheme X) {d : ℕ} (hdim : topologicalKrullDim X = (d : ℕ)) :
    ((d : ℕ) : WithBot ℕ∞) ≤ (⨆ M : X.Modules, injectiveDimension M) ∧
    (⨆ M : X.Modules, injectiveDimension M) ≤ ((2 * d : ℕ) : WithBot ℕ∞) := by
  sorry

theorem mathoverflow_112786 :
    ∀ (X : Scheme.{u}) [IsNoetherian X],
      IsRegularScheme X → HasFiniteKrullDim X →
        ∀ (M : X.Modules), injectiveDimension M ≠ ⊤ := by
  sorry

theorem globalInjectiveDimension_eq_zero_of_krullDim_zero (X : Scheme.{u}) [IsNoetherian X]
    (hreg : IsRegularScheme X) (hdim : topologicalKrullDim X = ((0 : ℕ) : WithBot ℕ∞)) :
    (⨆ M : X.Modules, injectiveDimension M) = ((0 : ℕ) : WithBot ℕ∞) := by
  sorry

theorem injectiveDimension_le_one_of_krullDim_le_one (X : Scheme.{u}) [IsNoetherian X]
    (hreg : IsRegularScheme X) (hdim : topologicalKrullDim X ≤ ((1 : ℕ) : WithBot ℕ∞))
    (M : X.Modules) :
    injectiveDimension M ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  sorry

theorem globalInjectiveDimension_eq_one_of_krullDim_one (X : Scheme.{u}) [IsNoetherian X]
    (hreg : IsRegularScheme X) (hdim : topologicalKrullDim X = ((1 : ℕ) : WithBot ℕ∞)) :
    (⨆ M : X.Modules, injectiveDimension M) = ((1 : ℕ) : WithBot ℕ∞) := by
  sorry

theorem regularLocal_spec_injectiveDimension_le (R : Type u) [CommRing R] [IsRegularLocalRing R]
    {d : ℕ} (hd : 1 ≤ d) (hdim : ringKrullDim R ≤ ((d : ℕ) : WithBot ℕ∞))
    (M : (Spec (CommRingCat.of R)).Modules) :
    injectiveDimension M ≤ ((2 * d - 1 : ℕ) : WithBot ℕ∞) := by
  sorry

theorem regularLocal_spec_globalInjectiveDimension_eq_two (R : Type u) [CommRing R]
    [IsRegularLocalRing R] (hdim : ringKrullDim R = ((2 : ℕ) : WithBot ℕ∞)) :
    (⨆ M : (Spec (CommRingCat.of R)).Modules, injectiveDimension M) =
      ((2 : ℕ) : WithBot ℕ∞) := by
  sorry

theorem specInt_module_vs_abelian_globalInjectiveDimension :
    (⨆ M : (Spec (CommRingCat.of ℤ)).Modules, injectiveDimension M) =
      ((1 : ℕ) : WithBot ℕ∞) ∧
    (⨆ F : TopCat.Sheaf AddCommGrpCat.{0} (Spec (CommRingCat.of ℤ)).toTopCat,
      injectiveDimension F) = ((2 : ℕ) : WithBot ℕ∞) := by
  sorry

def IsFlatModule {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∀ x : X, Module.Flat (X.presheaf.stalk x) (M.presheaf.stalk x)

def HasFlatResolutionLE {X : Scheme.{u}} : X.Modules → ℕ → Prop
  | M, 0 => IsFlatModule M
  | M, n + 1 =>
    ∃ S : ShortComplex X.Modules,
      S.ShortExact ∧ Nonempty (S.X₃ ≅ M) ∧ IsFlatModule S.X₂ ∧ HasFlatResolutionLE S.X₁ n

theorem hasFlatResolutionLE_of_stalk_krullDim_le (X : Scheme.{u}) (hreg : IsRegularScheme X)
    {d : ℕ} (hdim : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ (d : ℕ))
    (M : X.Modules) : HasFlatResolutionLE M d := by
  sorry

theorem hasFlatResolutionLE_of_krullDim_le (X : Scheme.{u}) [IsNoetherian X]
    (hreg : IsRegularScheme X) {d : ℕ} (hdim : topologicalKrullDim X ≤ (d : ℕ))
    (M : X.Modules) : HasFlatResolutionLE M d := by
  sorry

theorem mathoverflow_112786_flat_resolution :
    ∀ (X : Scheme.{u}) [IsNoetherian X],
      IsRegularScheme X → HasFiniteKrullDim X →
        ∀ (M : X.Modules), ∃ n : ℕ, HasFlatResolutionLE M n := by
  sorry

theorem isRegularScheme_iff_homological (X : Scheme.{u}) [IsNoetherian X]
    (hfin : HasFiniteKrullDim X) :
    (IsRegularScheme X ↔ ∀ M : X.Modules, injectiveDimension M ≠ ⊤) ∧
    (IsRegularScheme X ↔
      ∃ n : ℕ, ∀ M : X.Modules, injectiveDimension M ≤ ((n : ℕ) : WithBot ℕ∞)) ∧
    (IsRegularScheme X ↔ ∀ M : X.Modules, ∃ n : ℕ, HasFlatResolutionLE M n) ∧
    (IsRegularScheme X ↔ ∃ n : ℕ, ∀ M : X.Modules, HasFlatResolutionLE M n) := by
  sorry

end

end Mathoverflow112786
