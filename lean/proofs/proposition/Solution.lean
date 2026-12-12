import Target
import HyperlatticeProducts

theorem wishpool_solution : wishpool_target_prop := by
  intro n L meet join factors
  exact HyperlatticeProducts.product_classification
    (fun i => (factors i).2.1)
    (fun i => (factors i).2.2.1)
    (fun i => (factors i).2.2.2.2.1)
    (fun i => (factors i).2.2.2.2.2.2.1)
    (fun i => (factors i).2.2.2.2.2.2.2.1)
    (fun i => (factors i).2.2.2.2.2.2.2.2.1)
    (fun i => (factors i).2.2.2.2.2.2.2.2.2)
